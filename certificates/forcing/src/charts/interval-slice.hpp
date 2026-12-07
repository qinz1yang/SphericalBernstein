#pragma once

#define TENSOR_DEGREE 5
#define SPLINE_JET_ORDER 5
#include "cert_inputs.hpp"

namespace energy_interval {
inline Box ratio(long num, long den) { return Box::rational(mpq_class(num, den)); }
inline Box hull(Box first, Box second) { return {std::min(first.lo, second.lo), std::max(first.hi, second.hi)}; }
struct Data {
    Model base;
    std::vector<std::vector<Box>> polynomials, angle_polynomials;
    explicit Data(const std::string& path): base(path), polynomials(base.harmonic) {
        if (base.angular_degree < 11) throw std::runtime_error("Base model has fewer than twelve angular modes");
        polynomials.push_back(base.height);
        for (int index = 0; index <= base.angular_degree; ++index) {
            angle_polynomials.emplace_back(index + 1);
            angle_polynomials.back().back() = 1;
        }
    }

};

inline Box angle_value(const Box& coordinate) {
    const auto evaluate = [](Box point) { return (1 - point) * square(1 - 4 * point); };
    return hull(evaluate(Box(coordinate.hi, coordinate.hi)), evaluate(Box(coordinate.lo, coordinate.lo)));
}

}
