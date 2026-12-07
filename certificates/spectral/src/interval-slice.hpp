#pragma once

#define TENSOR_DEGREE 5
#define SPLINE_JET_ORDER 5
#include "cert_inputs.hpp"
#include "cert_formula.inc"

namespace energy_interval {
inline Box ratio(long num, long den) { return Box::rational(mpq_class(num, den)); }
inline Box hull(Box first, Box second) { return {std::min(first.lo, second.lo), std::max(first.hi, second.hi)}; }
inline Box positive_divide(const Box& numerator, const Box& denominator) {
    if (denominator.lo <= 0) throw Unresolved{};
    return numerator / denominator;
}

inline Box exact_cosine(int index, int count) {
    if (index == 0) return 1;
    if (2 * index > count) return -exact_cosine(count - index, count);
    if (2 * index == count) return 0;
    if (count == 3 && index == 1) return ratio(1, 2);
    if (count == 5 && (index == 1 || index == 2)) return (root(Box(5)) + (index == 1 ? 1 : -1)) / Box(4);
    if (count % 2) throw std::runtime_error("Unsupported cosine knot");
    return root((1 + exact_cosine(index, count / 2)) / Box(2));
}

inline std::vector<Box> exact_knots(int count) {
    std::vector<Box> result(tensor_degree, 0);
    for (int index = 0; index <= count; ++index) result.push_back((1 - exact_cosine(index, count)) / Box(2));
    result.insert(result.end(), tensor_degree, Box(1));
    return result;
}

struct Data {
    Model base;
    int rows, columns;
    Box tau, gate;
    std::vector<Box> row_knots, col_knots, controls, controls_hi;
    std::vector<std::vector<Box>> polynomials, angle_polynomials;

    Data(const std::string& base_path, const std::string& model_path) : base(base_path), polynomials(base.harmonic) {
        std::ifstream file(model_path);
        std::string tag;
        if (!(file >> tag >> rows >> columns) || tag != "NORMAL_SPLINE1" || rows < 3 || columns < 3
            || rows > 1024 || columns > 1024) throw std::runtime_error("Invalid spline header");
        tau = read_wide(file);
        gate = read_wide(file);
        row_knots = exact_knots(rows);
        col_knots = exact_knots(columns);
        for (int index = 0; index < 3 + (rows + tensor_degree - 3) * (columns + tensor_degree); ++index)
            controls.push_back(read_wide(file));
        if (file >> tag) throw std::runtime_error("Trailing spline controls");
        if (base.angular_degree < 11) throw std::runtime_error("Base model has fewer than twelve angular modes");
        polynomials.push_back(base.height);
        for (int index = 0; index <= base.angular_degree; ++index) {
            angle_polynomials.emplace_back(index + 1);
            angle_polynomials.back().back() = 1;
        }
    }

    void merge(const Data& other) {
        if (rows != other.rows || columns != other.columns || tau.lo != other.tau.lo || tau.hi != other.tau.hi
            || gate.lo != other.gate.lo || gate.hi != other.gate.hi) throw std::runtime_error("Spline span changes");
        controls_hi = other.controls;
    }

    Series spline_at(const std::vector<Box>& model_controls, int row, int col, const Series& radial, const Series& angular) const {
        Series radial_delta = radial, angular_delta = angular;
        radial_delta.term[0][0] = angular_delta.term[0][0] = 0;
        Series result, radial_power = 1;
        long row_factorial = 1;
        for (int dr = 0; dr <= order; ++dr) {
            if (dr) row_factorial *= dr;
            std::array<std::array<Box, tensor_degree + 1>, tensor_degree + 1> net;
            for (int slot = 0; slot <= tensor_degree; ++slot) {
                std::array<Box, tensor_degree + 1> control;
                for (int rr = 0; rr <= tensor_degree; ++rr) {
                    const int idx = row + rr;
                    control[rr] = model_controls[idx < 3 ? idx : 3 + (idx - 3) * (columns + tensor_degree) + col + slot];
                }
                const auto derived = derivative_controls(row_knots, row, control, dr);
                for (int rr = 0; rr <= tensor_degree - dr; ++rr) net[rr][slot] = derived[rr];
            }
            Series angular_power = 1;
            long col_factorial = 1;
            for (int dc = 0; dc <= order - dr; ++dc) {
                if (dc) col_factorial *= dc;
                std::array<Box, tensor_degree + 1> line;
                for (int rr = 0; rr <= tensor_degree - dr; ++rr)
                    line[rr] = spline_line(col_knots, col, angular.val(), derivative_controls(col_knots, col, net[rr], dc), dc);
                const auto value = spline_line(row_knots, row, radial.val(), line, dr) / Box(row_factorial * col_factorial);
                result = result + radial_power * angular_power * Series(value);
                angular_power = angular_power * angular_delta;
            }
            radial_power = radial_power * radial_delta;
        }
        return result;
    }

    Series spline(int row, int col, const Series& radial, const Series& angular) const {
        auto result = spline_at(controls, row, col, radial, angular);
        if (!controls_hi.empty()) {
            const auto upper = spline_at(controls_hi, row, col, radial, angular);
            for (int first = 0; first <= order; ++first) for (int second = 0; second <= order - first; ++second)
                result.term[first][second] = hull(result.term[first][second], upper.term[first][second]);
        }
        return result;
    }
};

inline Box angle_value(const Box& coordinate) {
    const auto evaluate = [](Box point) { return (1 - point) * square(1 - 4 * point); };
    return hull(evaluate(Box(coordinate.hi, coordinate.hi)), evaluate(Box(coordinate.lo, coordinate.lo)));
}

inline Series change_angle(const Series& input, const Box& wall) {
    const Box first = -3 * (1 - 4 * wall) * (3 - 4 * wall), second_half = 24 - 48 * wall;
    Series result;
    result.term[0][0] = input.term[0][0];
    result.term[1][0] = input.term[1][0];
    result.term[2][0] = input.term[2][0];
    result.term[0][1] = input.term[0][1] * first;
    result.term[1][1] = input.term[1][1] * first;
    result.term[0][2] = input.term[0][2] * square(first) + input.term[0][1] * second_half;
    result.term[3][0] = input.term[3][0];
    result.term[2][1] = input.term[2][1] * first;
    result.term[1][2] = input.term[1][2] * square(first) + input.term[1][1] * second_half;
    result.term[0][3] = input.term[0][3] * square(first) * first + 2 * input.term[0][2] * first * second_half
        - 16 * input.term[0][1];
    return result;
}

struct CenterChart {
    Chart graph;
    Series axial_scale;
};

inline CenterChart chart_raw(const Data& data, int row, int col, const Box& radial, const Box& angular, int jet_order) {
    order = jet_order;
    centered.coordinates(radial, angular);
    Series radius = radial, angle = angular;
    radius.term[1][0] = angle.term[0][1] = 1;
    const auto denominator = [&](const Box& scale) { return Series(scale) + (1 - Series(scale)) * radius; };
    Series base_coordinate = radius / denominator(data.base.tau);
    base_coordinate.term[0][0] = Profiles::map_range(radial, data.base.tau);
    const auto polynomials = poly_rows(base_coordinate, data.polynomials);
    const auto angular_polynomials = poly_rows(angle, data.angle_polynomials);
    const Series gate = radius / denominator(data.base.gate), cube = gate * sq(gate);
    Series shift, gate_power = cube;
    for (int index = 0; index <= data.base.angular_degree; ++index) {
        shift = shift + gate_power * angular_polynomials[index] * polynomials[index];
        gate_power = gate_power * cube;
    }
    Series radial_coordinate = radius / denominator(data.tau);
    radial_coordinate.term[0][0] = Box::intersect(Profiles::map_range(radial, data.tau),
        Box::hull(data.row_knots[row + tensor_degree], data.row_knots[row + tensor_degree + 1]));
    const auto gate_root = power(denominator(data.gate), -1);
    auto correction = gate_root * sq(gate_root) * data.spline(row, col, radial_coordinate, angle);
    tighten(shift, correction);
    auto result = graph_chart(radius, angle, polynomials.back(), shift, correction);
    const Series height_sq = radius * sq(radius) * angle * sq(polynomials.back());
    const Series displacement_sq = radius * sq(radius) * angle * sq(correction);
    auto axial_scale = result.cos_f * power(1 + height_sq, -1)
        + radius * sq(radius) * angle * trig_even(displacement_sq, 1) * correction * result.normal_z;
    tighten(result.plane, result.turn, result.height, axial_scale);
    if (axial_scale.val().lo <= 0) throw Unresolved{};
    return {result, axial_scale};
}

inline CenterChart chart(const Data& data, int row, int col, const Box& radial, const Box& angular, int jet_order) {
    if (radial.lo == radial.hi && angular.lo == angular.hi) return chart_raw(data, row, col, radial, angular, jet_order);
    const mpz_class radial_center = (radial.lo + radial.hi) / 2, angular_center = (angular.lo + angular.hi) / 2;
    const Box radial_point(radial_center, radial_center), angular_point(angular_center, angular_center);
    const Box stretch = Profiles::map_range(radial_point, data.tau);
    if (stretch.lo < data.row_knots[row + tensor_degree].hi || stretch.hi > data.row_knots[row + tensor_degree + 1].lo
        || angular_point.lo < data.col_knots[col + tensor_degree].hi || angular_point.hi > data.col_knots[col + tensor_degree + 1].lo)
        return chart_raw(data, row, col, radial, angular, jet_order);
    try {
        centered.record();
        chart_raw(data, row, col, radial_point, angular_point, jet_order + 1);
        centered.enclose();
        auto result = chart_raw(data, row, col, radial, angular, jet_order + 1);
        centered.mode = 0;
        return result;
    } catch (const std::logic_error&) {
        centered.mode = 0;
        return chart_raw(data, row, col, radial, angular, jet_order);
    } catch (...) {
        centered.mode = 0;
        throw;
    }
}

using Vector = std::array<Box, 3>;
inline Box dot(const Vector& left, const Vector& right) {
    return left[0] * right[0] + left[1] * right[1] + left[2] * right[2];
}

struct Slice {
    Box length, jacobian, tangent, normal, normal_z, trace, curvature_sq, compact_radius;
};

inline Slice slice(const CenterChart& center, const Box& radial, const Box& wall, const Box& d) {
    order = 2;
    const auto& graph = center.graph;
    const Series plane = change_angle(graph.plane, wall), turn = change_angle(graph.turn, wall), height = change_angle(graph.height, wall);
    Series radius = radial, wall_sq = wall;
    radius.term[1][0] = wall_sq.term[0][1] = 1;
    const Series cos_wall = (1 - wall_sq) * power(1 - wall_sq, -1);
    const Series invariant = cos_wall * (1 - 4 * wall_sq), focal = 3 - 4 * wall_sq;
    const Series rotate = invariant * focal * turn;
    const Series height_scale = radius * invariant * height;
    const Series horizontal_sq = sq(plane) + wall_sq * sq(rotate) + sq(height_scale);
    const Series normalizer = power(horizontal_sq, -1);
    const std::array<Series, 3> angular{(cos_wall * plane + wall_sq * rotate) * normalizer,
        (-plane + cos_wall * rotate) * normalizer, height_scale * normalizer};
    const Series axial_sq = sq(change_angle(center.axial_scale, wall));
    const Series lambda_jet = (1 - radius) * axial_sq;
    const Box lambda = lambda_jet.val();
    const Box lambda_bar = radial * horizontal_sq.val() * axial_sq.val();
    const Box lambda_s = 2 * lambda_bar * root(lambda * (lambda + d * lambda_bar));
    const Box negative_g_r = -lambda_jet.term[1][0];
    const Box r_s = -positive_divide(lambda_s, negative_g_r);
    const Box r_u = positive_divide(lambda_jet.term[0][1], negative_g_r);
    const Box g_ru = lambda_jet.term[1][1], g_rr = 2 * lambda_jet.term[2][0];
    const Box r_uu = positive_divide(2 * lambda_jet.term[0][2] + 2 * g_ru * r_u + g_rr * square(r_u), negative_g_r);
    const Box r_su = positive_divide(r_s * (g_ru + g_rr * r_u), negative_g_r);
    Vector point{}, first{}, second{}, motion{}, motion_z{};
    const Box cos = cos_wall.val(), sin = root(wall);
    for (int index = 0; index < 3; ++index) {
        const auto& field = angular[index];
        const auto value = field.val(), derivative = field.term[0][1] + r_u * field.term[1][0];
        const auto second_derivative = 2 * field.term[0][2] + 2 * r_u * field.term[1][1]
            + 2 * square(r_u) * field.term[2][0] + r_uu * field.term[1][0];
        const auto speed = r_s * field.term[1][0];
        const auto speed_derivative = r_su * field.term[1][0] + r_s * (field.term[1][1] + 2 * r_u * field.term[2][0]);
        if (index == 1) {
            point[index] = sin * value;
            first[index] = -cos * (value + 2 * wall * derivative);
            second[index] = sin * (-(value + 2 * wall * derivative) + 2 * (1 - wall) * (3 * derivative + 2 * wall * second_derivative));
            motion[index] = sin * speed;
            motion_z[index] = -cos * (speed + 2 * wall * speed_derivative);
        } else {
            point[index] = value;
            first[index] = -2 * sin * cos * derivative;
            second[index] = 2 * (1 - 2 * wall) * derivative + 4 * wall * (1 - wall) * second_derivative;
            motion[index] = speed;
            motion_z[index] = -2 * sin * cos * speed_derivative;
        }
    }
    const Box length_sq = square(first[0]) + square(first[1]) + square(first[2]);
    const Box length = root(length_sq);
    if (length.lo <= 0) throw Unresolved{};
    const Box normal_1_factored = (-2 * cos * (point[2] * (angular[0].term[0][1] + r_u * angular[0].term[1][0])
        - point[0] * (angular[2].term[0][1] + r_u * angular[2].term[1][0]))) / length;
    const Vector normal{(point[1] * first[2] - point[2] * first[1]) / length, sin * normal_1_factored,
        (point[0] * first[1] - point[1] * first[0]) / length};
    const Box section = dot(normal, second) / length_sq;
    const Box scale_focal = -angular[1].val();
    const Box plus = root(Box(3)) * point[0] + point[1], minus = root(Box(3)) * point[0] - point[1];
    const Box plus_scale = positive_divide(plus, root(Box(3)) * cos - sin);
    const Box minus_scale = positive_divide(minus, root(Box(3)) * cos + sin);
    if (!(scale_focal.lo > 0 && plus_scale.lo > 0 && minus_scale.lo > 0)) throw Unresolved{};
    const Box curv_focal = normal_1_factored / scale_focal;
    const Box curv_plus = -(root(Box(3)) * normal[0] + normal[1]) / plus;
    const Box curv_minus = -(root(Box(3)) * normal[0] - normal[1]) / minus;
    const Box b_z = dot(motion_z, normal) - section * dot(motion, first);
    return {length, length * scale_focal * plus_scale * minus_scale, dot(motion, first) / length, dot(motion, normal),
        b_z, -(section + curv_focal + curv_plus + curv_minus),
        square(section) + square(curv_focal) + square(curv_plus) + square(curv_minus), lambda};
}

template<class Function>
inline void charts(const Data& data, const Box& radial, const Box& wall, int jet_order, Function function) {
    const Box sigma = Profiles::map_range(radial, data.tau), angle = angle_value(wall);
    bool found = false;
    for (int row = 0; row < data.rows; ++row) {
        if (sigma.lo > data.row_knots[row + tensor_degree + 1].hi || sigma.hi < data.row_knots[row + tensor_degree].lo) continue;
        const auto radial_span = Profiles::map_range(Box::hull(data.row_knots[row + tensor_degree],
            data.row_knots[row + tensor_degree + 1]), Box(1) / data.tau);
        if (radial.lo > radial_span.hi || radial.hi < radial_span.lo) continue;
        const auto clipped_radial = Box::intersect(radial, radial_span);
        for (int col = 0; col < data.columns; ++col) {
            if (angle.lo > data.col_knots[col + tensor_degree + 1].hi || angle.hi < data.col_knots[col + tensor_degree].lo) continue;
            const auto angular = Box::intersect(angle, Box::hull(data.col_knots[col + tensor_degree], data.col_knots[col + tensor_degree + 1]));
            function(chart(data, row, col, clipped_radial, angular, jet_order), clipped_radial, angular, found);
            found = true;
        }
    }
    if (!found) throw Unresolved{};
}

inline Box compact_radius(const Data& data, const Box& radial, const Box& wall) {
    Box result;
    charts(data, radial, wall, 1, [&](const CenterChart& graph, const Box& local_r, const Box&, bool found) {
        const Box value = (1 - local_r) * square(graph.axial_scale.val());
        result = found ? hull(result, value) : value;
    });
    return result;
}

inline Box radial_monotonicity(const Data& data, const Box& radial, const Box& wall) {
    Box result;
    charts(data, radial, wall, 2, [&](const CenterChart& graph, const Box& local_r, const Box&, bool found) {
        const Box value = graph.axial_scale.val() - 2 * (1 - local_r) * graph.axial_scale.term[1][0];
        result = found ? hull(result, value) : value;
    });
    return result;
}

inline Slice enclose(const Data& data, const Box& radial, const Box& wall, const Box& d) {
    Slice result;
    charts(data, radial, wall, 3, [&](const CenterChart& graph, const Box& local_r, const Box&, bool found) {
            const auto sample = slice(graph, local_r, wall, d);
            if (!found) result = sample;
            else result = {hull(result.length, sample.length), hull(result.jacobian, sample.jacobian), hull(result.tangent, sample.tangent),
                hull(result.normal, sample.normal), hull(result.normal_z, sample.normal_z), hull(result.trace, sample.trace),
                hull(result.curvature_sq, sample.curvature_sq), hull(result.compact_radius, sample.compact_radius)};
    });
    return result;
}

struct Form {
    Box axial, angular, mixed, axial_linear, angular_linear, zeroth;
};

inline Form coefficients(const Slice& section, const Box& shift) {
    const Box tilt_sq = 1 + square(section.normal), volume = section.jacobian * root(tilt_sq);
    const Box drift = section.tangent / section.length, inverse_length_sq = Box(1) / square(section.length);
    const Box axial = volume / square(tilt_sq);
    const Box linear = volume * section.trace * section.normal / tilt_sq;
    const Box angular_linear = volume * section.normal * section.normal_z * inverse_length_sq / tilt_sq;
    return {axial + shift, axial * square(drift) + volume * inverse_length_sq / tilt_sq + shift, -axial * drift,
        linear, angular_linear - linear * drift, volume * (square(section.trace) - section.curvature_sq - 4) + shift};
}

inline Box tail_potential(Form form, bool left, const Box& retain) {
    if (left) form.axial = form.axial - retain;
    else form.angular = form.angular - retain;
    const Box determinant = form.axial * form.angular - square(form.mixed);
    if (!(form.axial.lo > 0 && determinant.lo > 0)) throw Unresolved{};
    const auto complement = (form.angular * square(form.axial_linear) + form.axial * square(form.angular_linear)
        - 2 * form.mixed * form.axial_linear * form.angular_linear) / determinant;
    return complement - form.zeroth;
}

inline Series square_root(const Series& value) { return value * power(value, -1); }

inline std::array<Series, 6> factored_form(const CenterChart& center, const Box& radial, const Box& wall, const Box& d,
                                          const Box& shift) {
    order = 3;
    centered.coordinates(radial, wall);
    const auto& graph = center.graph;
    const Series plane = change_angle(graph.plane, wall), turn = change_angle(graph.turn, wall), height = change_angle(graph.height, wall);
    Series radius = radial, wall_sq = wall;
    radius.term[1][0] = wall_sq.term[0][1] = 1;
    const auto cos_wall = square_root(1 - wall_sq);
    const auto invariant = cos_wall * (1 - 4 * wall_sq);
    const auto rotate = invariant * (3 - 4 * wall_sq) * turn;
    const auto height_scale = radius * invariant * height;
    auto horizontal_sq = sq(plane) + wall_sq * sq(rotate) + sq(height_scale);
    tighten(horizontal_sq);
    const auto normalizer = power(horizontal_sq, -1);
    auto first_axis = (cos_wall * plane + wall_sq * rotate) * normalizer;
    auto wall_axis = (-plane + cos_wall * rotate) * normalizer;
    auto last_axis = height_scale * normalizer;
    const auto axial_sq = sq(change_angle(center.axial_scale, wall));
    auto lambda = (1 - radius) * axial_sq;
    tighten(first_axis, wall_axis, last_axis, lambda);
    order = 2;
    auto lambda_r = ds(lambda);
    if (lambda_r.val().hi >= 0) throw Unresolved{};
    auto radial_angle = -dv(lambda) / lambda_r;
    const auto horizontal = radius * horizontal_sq * axial_sq;
    auto radial_speed = 2 * horizontal * square_root(lambda * (lambda + Series(d) * horizontal)) / lambda_r;
    tighten(radial_angle, radial_speed);
    const auto along = [&](const Series& value) { return dv(value) + radial_angle * ds(value); };
    auto first_angle = along(first_axis), wall_angle = along(wall_axis), last_angle = along(last_axis);
    auto first_speed = radial_speed * ds(first_axis), wall_speed = radial_speed * ds(wall_axis), last_speed = radial_speed * ds(last_axis);
    tighten(first_angle, wall_angle, last_angle, first_speed, wall_speed, last_speed);
    auto first_tangent = -2 * cos_wall * first_angle;
    auto wall_tangent = -cos_wall * (wall_axis + 2 * wall_sq * wall_angle);
    auto last_tangent = -2 * cos_wall * last_angle;
    tighten(first_tangent, wall_tangent, last_tangent);
    order = 1;
    auto length_sq = wall_sq * (sq(first_tangent) + sq(last_tangent)) + sq(wall_tangent);
    tighten(length_sq);
    const auto inv_length = power(length_sq, -1), length = length_sq * inv_length;
    auto normal_first = (wall_sq * wall_axis * last_tangent - last_axis * wall_tangent) * inv_length;
    auto normal_wall = (last_axis * first_tangent - first_axis * last_tangent) * inv_length;
    auto normal_last = (first_axis * wall_tangent - wall_sq * wall_axis * first_tangent) * inv_length;
    tighten(normal_first, normal_wall, normal_last);
    const auto first_second = 2 * (1 - 2 * wall_sq) * first_angle + 4 * wall_sq * (1 - wall_sq) * along(first_angle);
    const auto wall_second = -(wall_axis + 2 * wall_sq * wall_angle) + 2 * (1 - wall_sq) * (3 * wall_angle + 2 * wall_sq * along(wall_angle));
    const auto last_second = 2 * (1 - 2 * wall_sq) * last_angle + 4 * wall_sq * (1 - wall_sq) * along(last_angle);
    auto curvature = (normal_first * first_second + wall_sq * normal_wall * wall_second + normal_last * last_second) / length_sq;
    auto gap_pair = 3 * sq(first_axis) - wall_sq * sq(wall_axis);
    tighten(curvature, gap_pair);
    if (gap_pair.val().lo <= 0 || first_axis.val().lo <= 0 || wall_axis.val().hi >= 0) throw Unresolved{};
    const auto focal_curvature = -normal_wall / wall_axis;
    const auto pair_sum = -2 * (3 * first_axis * normal_first - wall_sq * wall_axis * normal_wall) / gap_pair;
    const auto pair_product = (3 * sq(normal_first) - wall_sq * sq(normal_wall)) / gap_pair;
    auto trace = -(curvature + focal_curvature + pair_sum);
    auto curvature_sq = sq(curvature) + sq(focal_curvature) + sq(pair_sum) - 2 * pair_product;
    auto jacobian = -length * wall_axis * gap_pair / (3 - 4 * wall_sq);
    const auto tangential_moment = first_speed * first_tangent + wall_speed * wall_tangent + last_speed * last_tangent;
    auto drift = tangential_moment / length_sq;
    auto speed = normal_first * first_speed + wall_sq * normal_wall * wall_speed + normal_last * last_speed;
    auto speed_z = -2 * cos_wall * (normal_first * along(first_speed) + normal_last * along(last_speed))
        - cos_wall * normal_wall * (wall_speed + 2 * wall_sq * along(wall_speed)) - curvature * tangential_moment;
    tighten(trace, curvature_sq, jacobian, drift, speed, speed_z);
    auto tilt = 1 + sq(speed);
    auto volume = jacobian * square_root(tilt);
    auto axial = volume / sq(tilt);
    auto linear = volume * trace * speed / tilt;
    auto angular_linear = volume * speed * speed_z / (tilt * length_sq);
    std::array<Series, 6> result{axial + Series(shift), axial * wall_sq * sq(drift) + volume / (tilt * length_sq) + Series(shift),
        -axial * drift, linear, angular_linear - linear * drift, volume * (sq(trace) - curvature_sq - 4) + Series(shift)};
    for (auto& field : result) tighten(field);
    return result;
}

inline Form enclose_form(const Data& data, const Box& radial, const Box& wall, const Box& d, const Box& shift) {
    std::array<Box, 6> result;
    charts(data, radial, wall, 4, [&](const CenterChart& graph, const Box& local_r, const Box& local_v, bool found) {
        auto form = factored_form(graph, local_r, wall, d, shift);
        const mpz_class center_r = (local_r.lo + local_r.hi) / 2, center_u = (wall.lo + wall.hi) / 2;
        const Box point_r(center_r, center_r), point_u(center_u, center_u), point_v = angle_value(point_u);
        if (point_v.lo >= local_v.lo && point_v.hi <= local_v.hi) {
            try {
                std::array<Box, 6> point_values;
                charts(data, point_r, point_u, 3, [&](const CenterChart& point_graph, const Box& actual_r, const Box&, bool point_found) {
                    const auto values = factored_form(point_graph, actual_r, point_u, d, shift);
                    for (int index = 0; index < 6; ++index)
                        point_values[index] = point_found ? hull(point_values[index], values[index].val()) : values[index].val();
                });
                for (int index = 0; index < 6; ++index)
                    form[index].term[0][0] = Box::intersect(form[index].val(), point_values[index]
                        + (local_r - point_r) * form[index].term[1][0] + (wall - point_u) * form[index].term[0][1]);
            } catch (const Unresolved&) {
            }
        }
        for (int index = 0; index < 6; ++index)
            result[index] = found ? hull(result[index], form[index].val()) : form[index].val();
    });
    const Box wall_root = root(wall);
    return {result[0], result[1], wall_root * result[2], result[3], wall_root * result[4], result[5]};
}
}
