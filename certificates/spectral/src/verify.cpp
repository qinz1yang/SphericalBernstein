#include "band.hpp"
#include <charconv>
#include "decimal.hpp"
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace energy_verify {
using Box = std::array<Binary, 6>;
using Block = std::array<std::array<Binary, 4>, 4>;
using Affine = std::array<Binary, 2>;

double endpoint(std::istream& input) {
    std::string token;
    std::uint64_t bits;
    if (!(input >> token) || token.size() != 16) throw std::runtime_error("Expected sixteen hexadecimal digits");
    const auto parsed = std::from_chars(token.data(), token.data() + token.size(), bits, 16);
    if (parsed.ec != std::errc{} || parsed.ptr != token.data() + token.size()) throw std::runtime_error("Invalid endpoint digits");
    double value;
    std::memcpy(&value, &bits, sizeof value);
    if (!std::isfinite(value)) throw std::runtime_error("Nonfinite input endpoint");
    return value;
}

Box coefficients(std::istream& input) {
    Box result;
    for (auto& interval : result) {
        const double low = endpoint(input), high = endpoint(input);
        if (low > high) throw std::runtime_error("Reversed interval");
        interval = Binary(low, high);
    }
    return result;
}

std::array<Binary, 3> moments(int index, int steps, bool focal) {
    const double start = double(index) / steps, end = double(index + 1) / steps;
    const Binary width(end - start);
    const Binary sum = Binary(start) + end;
    const std::array<Binary, 4> uniform{width, width * sum / 2.,
        width * (square(Binary(start)) + Binary(start) * end + square(Binary(end))) / 3.,
        width * sum * (square(Binary(start)) + square(Binary(end))) / 4.};
    return focal ? std::array<Binary, 3>{2. * (uniform[0] - uniform[1]), 2. * (uniform[1] - uniform[2]),
        2. * (uniform[2] - uniform[3])} : std::array<Binary, 3>{uniform[0], uniform[1], uniform[2]};
}

Binary product(const std::array<Binary, 3>& m, const Affine& first, const Affine& second) {
    return m[0] * first[0] * second[0] + m[1] * (first[0] * second[1] + first[1] * second[0]) + m[2] * first[1] * second[1];
}

double magnitude(Binary value) { return std::max(-value.lo, value.hi); }

double center(Binary value) { return (0.5 * Binary(value.lo) + 0.5 * Binary(value.hi)).lo; }

double error_from(Binary value, double chosen) { return magnitude(value - chosen); }

Binary scaled_error(double error, double scale) { return Binary(error) * scale; }

Block invert(Block left, int dimension) {
    Block right{};
    for (int index = 0; index < dimension; ++index) right[index][index] = 1;
    for (int index = 0; index < dimension; ++index) {
        const auto pivot = left[index][index];
        if (!(pivot.lo > 0)) throw std::runtime_error("Gram inverse pivot interval is not positive");
        for (int column = 0; column < dimension; ++column) {
            left[index][column] = column == index ? Binary(1) : left[index][column] / pivot;
            right[index][column] = right[index][column] / pivot;
        }
        for (int row = 0; row < dimension; ++row) if (row != index) {
            const auto multiplier = left[row][index];
            for (int column = 0; column < dimension; ++column) {
                if (column != index) left[row][column] = left[row][column] - multiplier * left[index][column];
                right[row][column] = right[row][column] - multiplier * right[index][column];
            }
            left[row][index] = 0;
        }
    }
    return right;
}

template<class Reader>
Block lower_with(Reader read, int steps, bool focal) {
    const std::array<Affine, 4> shapes{{{-1, 1}, {0, 1}, {focal ? -0.5 : -1., focal ? 0.5 : 1.}, {0, 1}}};
    const Affine one{1, 0};
    const int dimension = focal ? 3 : 4;
    Block gram{};
    std::array<Binary, 4> offset{};
    Binary mean, qmean, ell_mean;
    double absolute = 0, min_axial = INFINITY, min_det = INFINITY;
    double minimum = INFINITY, maximum = -INFINITY, nu = 0, ell_max = 0;
#ifdef H5_SHARP_VARIANCE
    const Binary axial_variance(13. / 128.);
    const Binary angular_variance = focal ? Binary(1.) / 14. : axial_variance;
#else
    const Binary axial_variance(0.125), angular_variance(focal ? 0.1875 : 0.125);
#endif
    for (int row = 0; row < steps; ++row) for (int col = 0; col < steps; ++col) {
        const std::array<std::array<Binary, 3>, 2> m{moments(row, steps, false), moments(col, steps, focal)};
        const auto [aa, bb, ab, la, lb, p] = read(row,col);
        const auto det = aa * bb - square(ab);
        if (!(aa.lo > 0 && det.lo > 0)) throw std::runtime_error("Principal interval is not positive definite");

        absolute = std::max({absolute, magnitude(la), magnitude(lb), magnitude(p)});
        min_axial = std::min(min_axial, aa.lo);
        min_det = std::min(min_det, det.lo);
        const std::array<std::array<Binary, 2>, 2> dual{{{bb / det, -ab / det}, {-ab / det, aa / det}}};
        const std::array<Binary, 2> drift{dual[0][0] * la + dual[0][1] * lb, dual[1][0] * la + dual[1][1] * lb};
        const Binary ell = la * drift[0] + lb * drift[1];
#ifdef H5_SHARP_VARIANCE
        const Binary upper_x((axial_variance * dual[0][0]).hi), upper_y((angular_variance * dual[1][1]).hi);
        const auto discriminant = square(upper_x - upper_y) + 4. * axial_variance * angular_variance * square(dual[0][1]);
        nu = std::max(nu, ((upper_x + upper_y + root(discriminant)) * 0.5).hi);
#else
        const double diagonal = std::max((axial_variance * dual[0][0]).hi, (angular_variance * dual[1][1]).hi);
        nu = std::max(nu, (Binary(diagonal) + root(axial_variance * angular_variance) * magnitude(dual[0][1])).hi);
#endif
        ell_max = std::max(ell_max, ell.hi);
        minimum = std::min(minimum, p.lo);
        maximum = std::max(maximum, p.hi);
        const auto mass = m[0][0] * m[1][0];
        mean = mean + mass * p;
        qmean = qmean + mass * square(p);
        ell_mean = ell_mean + mass * ell;
        for (int first = 0; first < dimension; ++first) {
            const int axis = first / 2;
            const auto edge_factor = product(m[axis], shapes[first], one);
            offset[first] = offset[first] + drift[axis] * edge_factor * m[1 - axis][0];
            for (int second = first; second < dimension; ++second) {
                const int other = second / 2;
                const auto integral = axis == other ? product(m[axis], shapes[first], shapes[second]) * m[1 - axis][0]
                    : edge_factor * product(m[other], shapes[second], one);
                gram[first][second] = gram[first][second] + integral * dual[axis][other];
            }
        }
    }
    const auto range = ((Binary(maximum) - minimum) / 2.).hi;
    const auto variance = std::max(0., (qmean - square(mean)).hi);
    const double oscillation = std::min(range, root(Binary(variance)).hi);
    const double mass_scale = std::max({std::abs(minimum), std::abs(maximum), ell_max});
    const double tau = (Binary(oscillation) * root(Binary(nu) * mass_scale)).hi;
    const Binary young = oscillation > 0 ? square(Binary(oscillation)) * nu / tau : Binary(0);
    const Binary loss = 2. * root(Binary(nu) * ell_max) + Binary(std::max(0., maximum)) * nu + young;
    const Binary eta((Binary(1.) - loss).lo);
    if (!(eta.lo > 0)) throw std::runtime_error("Variance estimate consumes all principal energy");
    for (int first = 0; first < dimension; ++first) gram[first][first] = gram[first][first].hi;
    for (int first = 0; first < dimension; ++first) for (int second = first + 1; second < dimension; ++second) {
        const double chosen = center(gram[first][second]), error = error_from(gram[first][second], chosen);
        const double balance = root(Binary(gram[first][first].hi) / gram[second][second].hi).hi;
        gram[first][first] = (gram[first][first] + scaled_error(error, balance)).hi;
        gram[second][second] = (gram[second][second] + Binary(error) / balance).hi;
        gram[first][second] = gram[second][first] = Binary(chosen);
    }

    for (double value : {nu, ell_max, maximum, oscillation, tau, eta.lo, absolute, min_axial, min_det})
        case_record::number(value);
    for (int row = 0; row < 4; ++row) for (int col = row; col < 4; ++col)
        case_record::number(row == col && row >= dimension ? 1. : gram[row][col].lo);
    for (const auto& moment : offset) case_record::box(moment);
    case_record::box(mean);
    case_record::box(ell_mean);
    auto result = invert(gram, dimension);
    double displacement_bound = 0, inverse_bound = 0;
    for (int face = 0; face < dimension; ++face) {
        const auto interval = 1. - offset[face] / eta;
        const double chosen = center(interval);
        displacement_bound = (Binary(displacement_bound) + square(Binary(error_from(interval, chosen)))).hi;
        offset[face] = chosen;
        Binary row_sum;
        for (int other = 0; other < dimension; ++other) row_sum = row_sum + magnitude(result[face][other]);
        inverse_bound = std::max(inverse_bound, row_sum.hi);
    }
    const auto drift_bound = eta * displacement_bound * inverse_bound;
    const double fraction = drift_bound.hi > 0 ? std::min(0.125,
        root(drift_bound / std::max({mass_scale, magnitude(mean), std::numeric_limits<double>::min()})).hi) : 0;
    const auto penalty = fraction > 0 ? Binary(drift_bound.hi) / fraction : Binary(0);
    const auto principal = eta * (1. - Binary(fraction));
    std::array<Binary, 4> coupling{};
    Binary pivot = -mean - tau - ell_mean / eta - penalty.hi;

    case_record::number(fraction);
    case_record::number(pivot.lo);
    for (const auto& chosen : offset) case_record::number(chosen.lo);
    pivot = pivot.lo;
    for (int first = 0; first < dimension; ++first) {
        for (int second = 0; second < dimension; ++second) {
            result[first][second] = principal * result[first][second];
            coupling[first] = coupling[first] + result[first][second] * offset[second];
        }
        pivot = pivot + coupling[first] * offset[first];
    }
    case_record::box(pivot);
    if (!(pivot.lo > 0)) throw std::runtime_error("Local mean pivot interval is not positive");
    for (int first = 0; first < dimension; ++first) for (int second = first; second < dimension; ++second)
        result[first][second] = (focal ? 0.5 : 1.) * (result[first][second] - coupling[first] * coupling[second] / pivot);
    return result;
}

Block lower(std::istream& input, int steps, bool focal) {
    return lower_with([&](int,int) { return coefficients(input); },steps,focal);
}

template<class Reader>
Block negative_trial_with(Reader read, int steps, bool focal) {
    const std::array<Affine, 2> linear{{{1, -1}, {0, 1}}}, derivative{{{-1, 0}, {1, 0}}};
    Block result{};
    for (int row = 0; row < steps; ++row) for (int col = 0; col < steps; ++col) {
        const auto t = moments(row, steps, false), y = moments(col, steps, focal);
        auto [aa, bb, ab, la, lb, p] = read(row,col);
        const double mixed = center(ab), mixed_error = error_from(ab, mixed);
        const double one = center(la), two = center(lb);
        const double first_error = error_from(la, one), second_error = error_from(lb, two);
        const double balance = aa.hi > 0 && bb.hi > 0 ? root(Binary(aa.hi) / bb.hi).hi : 1.;
        const auto potential_scale=magnitude(p);
        const auto scale = [&](double gradient) {
            return gradient > 0 && potential_scale > 0 ? root(Binary(gradient) / potential_scale).hi : 1.;
        };
        const double first_scale = scale(aa.hi), second_scale = scale(bb.hi);
        aa = (Binary(aa.hi) + scaled_error(mixed_error, balance) + Binary(first_error) / first_scale).hi;
        bb = (Binary(bb.hi) + Binary(mixed_error) / balance + Binary(second_error) / second_scale).hi;
        ab = mixed;
        la = one;
        lb = two;
        p = (p - scaled_error(first_error, first_scale) - scaled_error(second_error, second_scale)).lo;
        const auto integrate = [&](int first, int second, int diff_first, int diff_second) {
            const auto& f = diff_first == 0 ? derivative : linear;
            const auto& g = diff_second == 0 ? derivative : linear;
            const auto& h = diff_first == 1 ? derivative : linear;
            const auto& j = diff_second == 1 ? derivative : linear;
            return product(t, f[first % 2], g[second % 2]) * product(y, h[first / 2], j[second / 2]);
        };
        for (int first = 0; first < 4; ++first) for (int second = first; second < 4; ++second) {
            const auto form = aa * integrate(first, second, 0, 0) + bb * integrate(first, second, 1, 1)
                + ab * integrate(first, second, 1, 0) + ab * integrate(first, second, 0, 1)
                + la * integrate(first, second, 0, -1) + la * integrate(first, second, -1, 0)
                + lb * integrate(first, second, 1, -1) + lb * integrate(first, second, -1, 1)
                - p * integrate(first, second, -1, -1);
            result[first][second] = result[first][second] - (focal ? 0.5 : 1.) * form;
        }
    }
    return result;
}

Block negative_trial(std::istream& input, int steps, bool focal) {
    return negative_trial_with([&](int,int) { return coefficients(input); },steps,focal);
}

int run(std::istream& input) {
    std::string header, word;
    if (!std::getline(input, header)) throw std::runtime_error("Invalid table header");
    std::istringstream header_words(header);
    std::vector<std::string> fields;
    while (header_words >> word) fields.push_back(word);
    if (fields.size() != 4) throw std::runtime_error("Invalid table header");
    const std::string mode = fields[0];
    const int rows = decimal_natural(fields[1]), columns = decimal_natural(fields[2]), steps = decimal_natural(fields[3]);
    if ((mode != "lower" && mode != "trial")
        || rows < 2 || rows > 4096 || columns < 2 || columns > 256 || steps < 1 || steps > 128 || (steps & (steps - 1)))
        throw std::runtime_error("Invalid table header");
    const bool is_lower = mode == "lower";
    const int stride = 2 * columns - 1;
    const int dimension = is_lower ? rows * stride + columns : (rows - 1) * columns;
    Band band(dimension, is_lower ? stride : columns + 1);
    for (int row = 0; row < rows; ++row) for (int column = 0; column < columns; ++column) {
        const bool focal = column == columns - 1;
        const auto node = [&](int radial, int angular) {
            return radial == 0 || radial == rows || angular == 0 ? -1 : (radial - 1) * columns + angular - 1;
        };
        const int base = row * stride;
        const auto indices = is_lower ? std::array<int, 4>{base + column, base + stride + column,
            column ? base + columns + column - 1 : -1, focal ? -1 : base + columns + column}
            : std::array<int, 4>{node(row, column), node(row + 1, column), node(row, column + 1), node(row + 1, column + 1)};
        try {
            const auto block = is_lower ? lower(input, steps, focal) : negative_trial(input, steps, focal);
            for (int first = 0; first < 4; ++first) for (int second = first; second < 4; ++second)
                band.add(indices[first], indices[second], block[first][second]);
        } catch (const std::exception& error) {
            throw std::runtime_error("Cell " + std::to_string(row) + "," + std::to_string(column) + " " + error.what());
        }
        if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) throw std::runtime_error("Nonfinite cell arithmetic");
    }
    std::string extra;
    if (input >> extra) throw std::runtime_error("Unexpected trailing table entries");
    const int count = band.inertia();
    if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) throw std::runtime_error("Nonfinite elimination arithmetic");
    return is_lower ? count : dimension - count;
}
}

int main(int argc, char** argv) {
    static_assert(sizeof(double) == sizeof(std::uint64_t) && std::numeric_limits<double>::is_iec559);
    try {
        rounding();
        if (std::feclearexcept(FE_ALL_EXCEPT) != 0) throw std::runtime_error("Cannot clear floating point exceptions");
        if (argc == 1) {
            const int count = energy_verify::run(std::cin);
            if (auto* record = case_record::output()) record->close();
            std::cout << "certified matrix index bound " << count << '\n';
        } else if (argc == 4 && std::string(argv[1]) == "--check-cell") {
            const int steps = decimal_natural(argv[2]);
            if (steps < 1 || steps > 128 || (steps & (steps - 1))) throw std::runtime_error("Invalid subdivision count");
            const std::string cell = argv[3];
            if (cell != "regular" && cell != "focal") throw std::runtime_error("Cell type must be regular or focal");
            energy_verify::lower(std::cin, steps, cell == "focal");
            if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) throw std::runtime_error("Nonfinite cell arithmetic");
            std::string trailing;
            if (std::cin >> trailing) throw std::runtime_error("Trailing cell entries");
            if (auto* record = case_record::output()) record->close();
            std::cout << "certified local mean pivot, " << cell << " cell\n";
        } else throw std::runtime_error("Usage: energy-verify [--check-cell SUBDIVISIONS regular|focal] (pivots are recorded to RECORD_PATH when it is set)");
        return 0;
    } catch (const Unresolved&) {
        std::cerr << "Unresolved interval arithmetic\n";
        return 1;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
