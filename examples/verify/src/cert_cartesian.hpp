#pragma once
#include "axial.hpp"
#include "cert_geometry.hpp"

namespace cartesian_check {

using Vector = std::array<Series, 4>;

inline Series dot(const Vector& left, const Vector& right) {
    Series result;
    for (int index = 0; index < 4; ++index) result = result + left[index] * right[index];
    return result;
}

inline Vector unit(Vector vector) {
    Series scale = power(dot(vector, vector), -1);
    for (auto& entry : vector) entry = entry * scale;
    return vector;
}

inline Vector normal(const Vector& point, const Vector& meridian, const Vector& angular) {
    Vector result;
    for (int index = 0; index < 4; ++index) {
        int first = (index + 1) % 4;
        int second = (index + 2) % 4;
        int third = (index + 3) % 4;
        result[index] = (index % 2 ? 1 : -1) * (
            point[first] * (meridian[second] * angular[third] - meridian[third] * angular[second]) +
            point[second] * (meridian[third] * angular[first] - meridian[first] * angular[third]) +
            point[third] * (meridian[first] * angular[second] - meridian[second] * angular[first]));
    }
    return unit(result);
}

inline Vector differentiate(const Vector& vector, bool angular) {
    Vector result;
    for (int index = 0; index < 4; ++index) result[index] = angular ? dv(vector[index]) : ds(vector[index]);
    return result;
}

inline std::vector<Series> chebyshev(const Series& argument, int degree) {
    std::vector<Series> result{1, argument};
    for (int index = 2; index <= degree; ++index)
        result.push_back(2 * argument * result[index - 1] - result[index - 2]);
    return result;
}

inline Series product_sum(const std::vector<Box>& coefficients, const std::vector<Series>& basis) {
    Series total;
    for (size_t index = 0; index < coefficients.size(); ++index)
        total = total + Series(coefficients[index]) * basis[index];
    return total;
}

inline Series spline_value(const std::vector<Box>& knots, int span, const Series& coordinate,
                           std::array<Series, (tensor_degree+1)> controls) {
    for (int step = 1; step <= tensor_degree; ++step) {
        for (int slot = tensor_degree; slot >= step; --slot) {
            int index = span + slot;
            Series fraction = (coordinate - Series(knots[index])) / Series(knots[index + (tensor_degree+1) - step] - knots[index]);
            controls[slot] = (1 - fraction) * controls[slot - 1] + fraction * controls[slot];
        }
    }
    return controls[tensor_degree];
}

inline int locate(const std::vector<Box>& knots, Box coordinate) {
    for (int slot = tensor_degree; slot + (tensor_degree+1) < int(knots.size()); ++slot) {
        if (knots[slot].hi < coordinate.lo && coordinate.hi < knots[slot + 1].lo) return slot - tensor_degree;
    }
    throw NotEstablished("Calibration site must be interior to an exact span");
}

inline void compare(Box first, Box second) {
    Box difference = first - second;
    if (difference.lo > 0 || difference.hi < 0 || difference.abs_upper() >= Box(1).hi / (1L << 26))
        throw NotEstablished("Agreement of the Cartesian trace, derivatives, stretch or gradient norm with the factored checker not established");
}

inline void check(const Inputs& input, Box half_beta, Box half_wall_gap) {
    order = 4;
    Series beta_increment, delta_increment;
    beta_increment.term[1][0] = delta_increment.term[0][1] = 1;
    auto sin_cos = [](const Series& change, Box sine, Box cosine) {
        Series incremental_cosine = trig_even(sq(change), 0);
        Series incremental_sine = change * trig_even(sq(change), 1);
        return std::pair{Series(sine) * incremental_cosine + Series(cosine) * incremental_sine,
                         Series(cosine) * incremental_cosine - Series(sine) * incremental_sine};
    };
    const auto [radius, axial] = sin_cos(beta_increment, 2 * half_beta / (1 + square(half_beta)),
                                        (1 - square(half_beta)) / (1 + square(half_beta)));
    const auto [sine, cosine] = sin_cos(delta_increment, -2 * half_wall_gap / (1 + square(half_wall_gap)),
                                       (1 - square(half_wall_gap)) / (1 + square(half_wall_gap)));
    Series square_radius = sq(radius), wall = cosine * (4 * sq(cosine) - 3);
    const Series axial_squared = sq(axial);
    Series focal = sine * (4 * sq(sine) - 3), angular = sq(wall);
    auto stretch = [&](Box scale) { return square_radius / (square_radius + Series(scale) * axial_squared); };
    auto radial_basis = chebyshev(2 * stretch(input.base.tau) - 1, 36);
    auto angular_basis = chebyshev(2 * angular - 1, input.base.angular_degree);
    auto odd_basis = chebyshev(wall, 23);
    Series height = radius * square_radius * wall * product_sum(input.base.height, radial_basis);
    Series gate = stretch(input.base.gate), gate_cube = gate * sq(gate), shift_sum;
    Series gate_power = gate_cube;
    for (int index = 0; index <= input.base.angular_degree; ++index) {
        shift_sum = shift_sum + gate_power * angular_basis[index] * product_sum(input.base.harmonic[index], radial_basis);
        gate_power = gate_power * gate_cube;
    }
    Series turn = wall * focal * shift_sum, turn_scale = power(1 + sq(turn), -1);
    Vector base = unit({radius * (cosine - turn * sine) * turn_scale,
                        radius * (sine + turn * cosine) * turn_scale, axial, height});
    Series slope = radius * power(square_radius + Series(input.base.gate) * sq(axial), -1);
    Series cube = slope * sq(slope), correction;
    gate_power = cube;
    for (int index = 0; index < 12; ++index) {
        correction = correction + gate_power * odd_basis[2 * index + 1]
            * product_sum(input.radial.at(input.base.angular_degree + 2 + index), radial_basis);
        gate_power = gate_power * sq(cube);
    }
    Series sigma = stretch(input.tau);
    int row = locate(input.rows, sigma.val()), col = locate(input.cols, angular.val());
    if(sigma.val().lo < ((Box(1)-cosine_knot(1,256))/Box(128)).hi) throw Unresolved{};
    std::array<Series, (tensor_degree+1)> radial_controls;
    for (int radial_slot = 0; radial_slot <= tensor_degree; ++radial_slot) {
        std::array<Series, (tensor_degree+1)> angular_controls;
        int radial_index = row + radial_slot;
        for (int slot = 0; slot <= tensor_degree; ++slot) {
            int index = radial_index < 3 ? radial_index : 3 + (radial_index - 3) * (input.nc + tensor_degree) + col + slot;
            angular_controls[slot] = input.spline.at(index);
        }
        radial_controls[radial_slot] = spline_value(input.cols, col, angular, angular_controls);
    }
    slope = radius * power(square_radius + Series(input.gate) * sq(axial), -1);
    correction = correction + wall * slope * sq(slope) * spline_value(input.rows, row, sigma, radial_controls);
    order = 3;
    Vector base_normal = normal(base, differentiate(base, false), differentiate(base, true));
    Vector graph, speed;
    Series cosine_height = trig_even(sq(correction), 0), sine_height = correction * trig_even(sq(correction), 1);
    for (int index = 0; index < 4; ++index) {
        graph[index] = cosine_height * base[index] + sine_height * base_normal[index];
        speed[index] = cosine_height * base_normal[index] - sine_height * base[index];
    }
    order = 2;
    Vector meridian = differentiate(graph, false), angle = differentiate(graph, true);
    Vector graph_normal = normal(graph, meridian, angle);
    Series metric_bb = dot(meridian, meridian), metric_bd = dot(meridian, angle), metric_dd = dot(angle, angle);
    order = 1;
    Series trace = (metric_dd * dot(differentiate(meridian, false), graph_normal)
        - 2 * metric_bd * dot(differentiate(meridian, true), graph_normal)
        + metric_bb * dot(differentiate(angle, true), graph_normal)) / (metric_bb * metric_dd - sq(metric_bd));
    Series root_three = root(Box(3));
    trace = trace - graph_normal[1] / graph[1] - (AXIAL-1) * graph_normal[2] / graph[2];
    for (int sign : {-1, 1})
        trace = trace - (root_three * graph_normal[0] + sign * graph_normal[1]) / (root_three * graph[0] + sign * graph[1]);
    auto local = [](Box value, const std::vector<Box>& knots, int span) {
        return (value - knots[span + tensor_degree]) / (knots[span + (tensor_degree+1)] - knots[span + tensor_degree]);
    };
    Box sbox, vbox;
    auto factored = evaluate(input, row, col, local(sigma.val(), input.rows, row),
                             local(angular.val(), input.cols, col), sbox, vbox);
    compare(trace.val(), radius.val() * wall.val() * factored.factor);
    compare(trace.term[1][0], axial.val() * wall.val() * (factored.factor + 2 * sbox * factored.ds));
    compare(trace.term[0][1], 3 * radius.val() * focal.val() * (factored.factor + 2 * vbox * factored.dv));
    compare(dot(graph_normal, speed).val(), factored.stretch);
    Box beta_trace=trace.term[1][0], delta_trace=trace.term[0][1];
    Box gradient_square=(metric_dd.val()*square(beta_trace)-2*metric_bd.val()*beta_trace*delta_trace
                         +metric_bb.val()*square(delta_trace))/(metric_bb.val()*metric_dd.val()-square(metric_bd.val()));
    compare(root(gradient_square),factored.induced_gradient);
}

}
