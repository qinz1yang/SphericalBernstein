#pragma once

#include "dyadic.hpp"

#include <fstream>
#include <string>
#include <vector>

using Jet = std::array<Interval, 4>;
using Basis = std::vector<Jet>;

inline Jet multiply(const Jet& left, const Jet& right) {
    return {left[0] * right[0], left[1] * right[0] + left[0] * right[1],
            left[2] * right[0] + 2 * left[1] * right[1] + left[0] * right[2],
            left[3] * right[0] + 3 * (left[2] * right[1] + left[1] * right[2]) + left[0] * right[3]};
}

inline Jet compose(const Jet& outer, const Jet& inner) {
    const auto first_sq = square(inner[1]);
    return {outer[0], outer[1] * inner[1], outer[2] * first_sq + outer[1] * inner[2],
            outer[3] * first_sq * inner[1] + 3 * outer[2] * inner[1] * inner[2] + outer[1] * inner[3]};
}

inline Interval read_dyadic(std::istream& input) {
    mpz_class mantissa;
    int exponent;
    if (!(input >> mantissa >> exponent) || abs(mantissa) >= (mpz_class(1) << 53) ||
        exponent < -1126 || exponent > 971 ||
        (exponent < -1074 && !mpz_divisible_2exp_p(mantissa.get_mpz_t(), -1074 - exponent)))
        throw std::runtime_error("Invalid dyadic field");
    const int shift = exponent + static_cast<int>(Interval::bits);
    if (shift >= 0) {
        mantissa <<= shift;
        return {mantissa, mantissa};
    }
    return {mantissa >> -shift, -((-mantissa) >> -shift)};
}

struct Chebyshev {
    static constexpr int order = 8;
    using Taylor = std::array<Interval, order + 1>;
    std::vector<Taylor> endpoint;

    explicit Chebyshev(int degree) : endpoint(degree + 1) {
        for (int index = 0; index <= degree; ++index) {
            endpoint[index][0] = 1;
            mpz_class exact = 1;
            for (int derivative = 1; derivative <= std::min(index, order); ++derivative) {
                exact *= 2 * (index * index - (derivative - 1) * (derivative - 1));
                exact /= 2 * derivative - 1;
                const mpz_class scaled = exact << Interval::bits;
                endpoint[index][derivative] = {scaled, scaled};
            }
        }
    }

    std::vector<Taylor> center(const Interval& point) const {
        std::vector<Taylor> values(endpoint.size());
        values[0][0] = 1;
        const Interval argument = 2 * point - 1;
        if (values.size() > 1) {
            values[1][0] = argument;
            values[1][1] = 2;
        }
        for (std::size_t index = 2; index < values.size(); ++index) {
            for (int derivative = 0; derivative < order; ++derivative) {
                values[index][derivative] = 2 * argument * values[index-1][derivative] - values[index-2][derivative];
                if (derivative > 0)
                    values[index][derivative] = values[index][derivative] + 4 * derivative * values[index-1][derivative-1];
            }
        }
        return values;
    }

    static Jet enclose(const Taylor& at_center, const Taylor& bounds, const Interval& offset, int derivatives) {
        Jet answer;
        for (int derivative = 0; derivative <= derivatives; ++derivative) {
            Interval value = Interval::hull(-bounds[order], bounds[order]);
            for (int term = order - 1; term >= derivative; --term)
                value = at_center[term] + offset * (value / Interval(term + 1 - derivative));
            answer[derivative] = Interval::intersect(value, Interval::hull(-bounds[derivative], bounds[derivative]));
        }
        return answer;
    }
};

struct Model {
    int height_degree, radial_degree, angular_degree;
    Interval tau, gate;
    std::vector<Interval> height;
    std::vector<std::vector<Interval>> harmonic;

    explicit Model(const std::string& path) {
        std::ifstream input(path);
        load(input, path);
    }

    explicit Model(std::istream& input) { load(input, "stream"); }

private:
    void load(std::istream& input, const std::string& path) {
        std::string version;
        if (!(input >> version >> height_degree >> radial_degree >> angular_degree) ||
            (version != "CARTAN_MODEL_V1" && version != "CARTAN_MODEL_V2") ||
            std::min({height_degree, radial_degree, angular_degree}) < 0 ||
            std::max({height_degree, radial_degree, angular_degree}) > 64)
            throw std::runtime_error("Invalid model header: " + path);
        tau = read_dyadic(input);
        gate = version == "CARTAN_MODEL_V2" ? read_dyadic(input) : tau;
        if (tau.lo <= 0 || gate.lo < 0) throw std::runtime_error("Invalid or unresolved model scale");
        if (gate.hi == 0) gate = tau;
        if (gate.lo <= 0) throw std::runtime_error("Unresolved gate scale");
        height.resize(height_degree + 1);
        harmonic.assign(angular_degree + 1, std::vector<Interval>(radial_degree + 1));
        for (auto& coefficient : height) coefficient = read_dyadic(input);
        for (auto& row : harmonic) for (auto& coefficient : row) coefficient = read_dyadic(input);
        if (input >> version) throw std::runtime_error("Trailing model data");
    }
};

struct Cell {
    Interval box, middle;

    Cell(unsigned depth, const mpz_class& index) {
        const mpz_class step = mpz_class(1) << (Interval::bits - depth);
        box = {step * index, step * (index + 1)};
        const mpz_class center = (box.lo + box.hi) >> 1;
        middle = {center, center};
    }
    explicit Cell(Interval point) : box(point), middle(std::move(point)) {}
};

struct Radial {
    Interval s, center;
    Jet height, height_center;
    std::vector<Jet> gates, gates_center;
};

struct Angular {
    Cell cell;
    Basis basis, centers;
};

struct Profiles {
    const Model& model;
    Chebyshev radial_basis, angular_basis;
    std::vector<Chebyshev::Taylor> radial_bounds;

    explicit Profiles(const Model& m)
        : model(m), radial_basis(std::max(m.height_degree, m.radial_degree)), angular_basis(m.angular_degree) {
        radial_bounds.push_back(bound(m.height));
        for (const auto& row : m.harmonic) radial_bounds.push_back(bound(row));
    }

    Chebyshev::Taylor bound(const std::vector<Interval>& coefficients) const {
        Chebyshev::Taylor result;
        for (std::size_t index = 0; index < coefficients.size(); ++index) {
            const mpz_class absolute = coefficients[index].abs_upper();
            for (int derivative = 0; derivative <= Chebyshev::order; ++derivative)
                result[derivative] = result[derivative] + Interval(absolute, absolute) * radial_basis.endpoint[index][derivative];
        }
        return result;
    }

    static Chebyshev::Taylor combine(const std::vector<Interval>& coefficients,
                                    const std::vector<Chebyshev::Taylor>& basis) {
        Chebyshev::Taylor result;
        for (std::size_t index = 0; index < coefficients.size(); ++index)
            for (int derivative = 0; derivative < Chebyshev::order; ++derivative)
                result[derivative] = result[derivative] + coefficients[index] * basis[index][derivative];
        return result;
    }

    static Interval map_at(const Interval& unit, const Interval& scale) {
        return unit / (unit + scale * (1 - unit));
    }

    static Interval map_range(const Interval& unit, const Interval& scale) {
        return Interval::intersect(Interval::hull(map_at(Interval(unit.lo, unit.lo), scale),
                                                  map_at(Interval(unit.hi, unit.hi), scale)),
                                   Interval::hull(0, 1));
    }

    static Jet map_jet(const Interval& s, const Interval& scale, const Interval& values) {
        const Interval den = scale + (1 - scale) * s;
        const Interval first = scale / square(den);
        const Interval factor = (1 - scale) / den;
        return {values, first, -2 * factor * first, 6 * square(factor) * first};
    }

    Radial radial(const Cell& cell, int derivatives) const {
        Radial result;
        const Interval inverse_scale = Interval(1) / model.tau;
        result.s = map_range(cell.box, inverse_scale);
        result.center = map_range(cell.middle, inverse_scale);
        const Jet coordinate = map_jet(result.s, model.tau, cell.box);
        const Jet coordinate_center = map_jet(result.center, model.tau, cell.middle);
        const Jet gate = map_jet(result.s, model.gate, map_range(result.s, model.gate));
        const Jet gate_center = map_jet(result.center, model.gate, map_range(result.center, model.gate));
        const Jet cube = multiply(multiply(gate, gate), gate);
        const Jet cube_center = multiply(multiply(gate_center, gate_center), gate_center);
        auto power = cube;
        auto power_center = cube_center;
        const auto basis = radial_basis.center(cell.middle);
        const auto enclose = [&](const std::vector<Interval>& coefficients, std::size_t index) {
            const auto center = combine(coefficients, basis);
            return std::pair{compose(Chebyshev::enclose(center, radial_bounds[index], cell.box - cell.middle, derivatives), coordinate),
                             compose(Chebyshev::enclose(center, radial_bounds[index], 0, 2), coordinate_center)};
        };
        const auto height = enclose(model.height, 0);
        result.height = height.first;
        result.height_center = height.second;
        for (int index = 0; index <= model.angular_degree; ++index) {
            const auto polynomial = enclose(model.harmonic[index], index + 1);
            result.gates.push_back(multiply(power, polynomial.first));
            result.gates_center.push_back(multiply(power_center, polynomial.second));
            power = multiply(power, cube);
            power_center = multiply(power_center, cube_center);
        }
        return result;
    }

    Angular angular(const Cell& cell) const {
        Angular result{cell, {}, {}};
        const auto basis = angular_basis.center(cell.middle);
        for (int index = 0; index <= model.angular_degree; ++index) {
            result.basis.push_back(Chebyshev::enclose(basis[index], angular_basis.endpoint[index], cell.box - cell.middle, 3));
            result.centers.push_back(Chebyshev::enclose(basis[index], angular_basis.endpoint[index], 0, 2));
        }
        return result;
    }
};

using AngularJet = std::array<Jet, 4>;

inline AngularJet tensor(const std::vector<Jet>& radial, const Basis& angular, int order) {
    AngularJet result;
    for (int ds = 0; ds <= order; ++ds)
        for (int dv = 0; ds + dv <= order; ++dv)
            for (std::size_t index = 0; index < angular.size(); ++index)
                result[ds][dv] = result[ds][dv] + radial[index][ds] * angular[index][dv];
    return result;
}
