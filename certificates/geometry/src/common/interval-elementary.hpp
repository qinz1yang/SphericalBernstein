#pragma once

#include "interval-slice.hpp"

namespace energy_interval {
inline Box midpoint(Box value) {
    const mpz_class center = (value.lo + value.hi) / 2;
    return {center, center};
}

inline Box from_double(double value) {
    mpq_class exact;
    mpq_set_d(exact.get_mpq_t(), value);
    return Box::rational(exact);
}

inline double approximate(Box value) {
    return std::ldexp(midpoint(value).lo.get_d(), -static_cast<int>(Box::bits));
}

inline Box interval_tail(Box value, Box error) {
    return {value.lo - error.abs_upper(), value.hi + error.abs_upper()};
}

inline Box exponential_point(Box value) {
    if (value.hi < 0) return Box(1) / exponential_point(-value);
    unsigned scaling = 0;
    while (value.hi > ratio(1, 2).hi) {
        value = value / Box(2);
        ++scaling;
    }
    Box sum(1), term(1);
    for (int index = 1; index <= 48; ++index) {
        term = term * value / Box(index);
        sum = sum + term;
    }
    sum = interval_tail(sum, 2 * term * value / Box(49));
    while (scaling--) sum = square(sum);
    return sum;
}

inline Box exponential(Box value) {
    return hull(exponential_point(Box(value.lo, value.lo)), exponential_point(Box(value.hi, value.hi)));
}

inline Box log_series(Box value) {
    const Box argument = (value - 1) / (value + 1), squared = square(argument);
    Box sum(0), term(argument);
    for (int index = 0; index < 56; ++index) {
        sum = sum + term / Box(2 * index + 1);
        term = term * squared;
    }
    return 2 * interval_tail(sum, term / (Box(113) * (1 - squared)));
}

inline Box logarithm_point(Box value) {
    if (value.lo <= 0) throw Unresolved{};
    const Box one(1), two(2);
    static const Box log_two = log_series(two);
    int scale = 0;
    while (value.hi > two.hi) { value = value / two; ++scale; }
    while (value.lo < one.lo) { value = 2 * value; --scale; }
    return log_series(value) + scale * log_two;
}

inline Box logarithm(Box value) {
    return hull(logarithm_point(Box(value.lo, value.lo)), logarithm_point(Box(value.hi, value.hi)));
}

inline Box arctangent_reciprocal(int divisor) {
    const Box argument = ratio(1, divisor), squared = square(argument);
    Box term = argument, sum(0);
    for (int index = 0; index < 48; ++index) {
        sum = sum + term / Box(2 * index + 1);
        term = -term * squared;
    }
    return interval_tail(sum, term / Box(97));
}

inline Box pi_bound() {
    return 16 * arctangent_reciprocal(5) - 4 * arctangent_reciprocal(239);
}

inline Box sinc(Box value) {
    const auto squared = square(value);
    if (squared.hi > Box(3).hi) throw Unresolved{};
    Box sum(1), term(1);
    for (int index = 1; index <= 32; ++index) {
        term = -term * squared / Box((2 * index) * (2 * index + 1));
        sum = sum + term;
    }
    return interval_tail(sum, term * squared / Box(66 * 67));
}

inline Box sine_range(Box angle) {
    const auto scalar = [](const mpz_class& endpoint) {
        const Box point(endpoint, endpoint);
        return point * sinc(point);
    };
    // sinc bounds the angle by sqrt(3) < pi, so the only interior extrema are at +-pi/2.
    Box result = hull(scalar(angle.lo), scalar(angle.hi));
    const Box half_pi = pi_bound() / Box(2);
    if (angle.hi >= half_pi.lo) result.hi = Box(1).hi;
    if (angle.lo <= (-half_pi).hi) result.lo = Box(-1).lo;
    return result;
}

inline Box log_weight_ratio(Box d, Box inverse_q_sq) {
    const auto scalar = [&](const mpz_class& argument, const mpz_class& inverse_square) {
        const Box parameter(argument, argument), factor(inverse_square, inverse_square);
        if (argument == 0) return factor;
        return logarithm(1 + parameter * factor) / parameter;
    };
    return hull(scalar(d.hi, inverse_q_sq.lo), scalar(d.lo, inverse_q_sq.hi));
}

inline Box weight(Box d, Box q, Box log_q) {
    const auto inverse_sq = Box(1) / square(q);
    return exponential(-5 * log_q - (3 + 5 * d) * log_weight_ratio(d, inverse_sq) / Box(2));
}
}
