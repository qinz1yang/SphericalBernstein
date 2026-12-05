#pragma once

#include "profiles.hpp"

#include <type_traits>

template<class Number>
struct Geometry {
    Number height, focal, normal_square, residual_factor;
};

template<class Number>
Geometry<Number> geometry(const Number& s, const Number& v, const Number& height,
                          const Number& as, const Number& ass, const Number& shift,
                          const Number& gs, const Number& gv, const Number& gss,
                          const Number& gsv, const Number& gvv, int mult, int axial) {
    const auto axial_sq = Number(1) - s;
    const auto focal_sq = Number(1) - v;
    const auto parity = Number(1) - 2 * v;
    const auto product_sq = v * focal_sq;
    const auto s_sq = square(s);
    const auto shift_sq = square(shift);
    const auto q_sq = product_sq * shift_sq;
    const auto denom = Number(1) + q_sq;
    const auto q_delta = 3 * parity * shift + 6 * product_sq * gv;
    const auto theta_d = Number(1) + q_delta / denom;
    const auto theta_b = 2 * gs / denom;
    const auto theta_bb = (4 * s * axial_sq * gss + 2 * (Number(1) - 2 * s) * gs
        - 4 * product_sq * shift * s * axial_sq * theta_b * gs) / denom;
    const auto theta_bd = (6 * parity * gs + 12 * product_sq * gsv
        - 2 * product_sq * shift * theta_b * q_delta) / denom;
    const auto theta_dd = (-36 * shift + 54 * parity * gv + 36 * product_sq * gvv
        - 2 * shift * square(q_delta) / denom) / denom;

    const auto height_b = 3 * height + 2 * s * as;
    const auto length_sq = Number(1) + s * s_sq * v * square(height);
    const auto normal_b = Number(0) - height_b * theta_d + 3 * s * focal_sq * height * theta_b;
    const auto normal_base = (Number(0) - s * height) * theta_d;
    const auto normal_rad = normal_base + axial_sq * normal_b;
    const auto normal_axial = normal_base - s * normal_b;
    const auto normal_sq = length_sq * square(theta_d) + 9 * s_sq * focal_sq * square(height)
        + axial_sq * v * s_sq * square(normal_b);
    const auto focal = Number(1) - 3 * v * shift + product_sq * shift_sq * (v * shift - 3);
    const auto sin_triple = Number(1) - 3 * q_sq + focal_sq * shift * (Number(3) - q_sq);
    const auto result = Geometry<Number>{height, focal, normal_sq, Number(0)};
    if constexpr (std::is_same_v<Number, Interval>) {
        if (focal.lo <= 0 || normal_sq.lo <= 0 || height.lo <= 0) return result;
    }

    const auto metric_bb = Number(1) + s_sq * axial_sq * v *
        (focal_sq * square(theta_b) + square(height_b) / length_sq);
    const auto metric_bd = s * theta_b * theta_d + 3 * s_sq * height_b * height / length_sq;
    const auto metric_dd = square(theta_d) + 9 * s_sq * focal_sq * square(height) / length_sq;
    const auto second_bb = Number(0) - normal_base - s_sq * axial_sq * product_sq * square(theta_b) * normal_rad
        - 3 * s * focal_sq * height * (2 * axial_sq * theta_b + theta_bb)
        + ((Number(0) - s * height_b) + 2 * axial_sq * (3 * height + s * (7 * as + 2 * s * ass))) * theta_d;
    const auto second_bd = (Number(0) - s * v * theta_b) * theta_d * normal_rad
        - 3 * height * (theta_d + s * theta_bd) + 3 * height_b * theta_d;
    const auto second_dd = (Number(0) - square(theta_d)) * normal_rad
        - 3 * focal_sq * height * theta_dd - 9 * height * theta_d;
    const auto orbit = 3 * mult * ((Number(0) - normal_rad) - 3 * height * sin_triple / focal)
        - (axial - 1) * normal_axial;
    const auto section = metric_dd * second_bb - 2 * axial_sq * focal_sq * metric_bd * second_bd + metric_bb * second_dd;
    return {height, focal, normal_sq, root(length_sq) / root(normal_sq) *
        (length_sq * section / normal_sq + orbit)};
}

inline Geometry<Interval> evaluate(const Interval& s, const Interval& v, const Jet& a,
                                   const AngularJet& g, int mult, int axial) {
    return geometry(s, v, a[0], a[1], a[2], g[0][0], g[1][0], g[0][1], g[2][0], g[1][1], g[0][2], mult, axial);
}

inline Differential derivative(const Interval& s, const Interval& v, const Jet& a,
                               const AngularJet& g, int mult, int axial) {
    const auto entry = [&](int ds, int dv) -> Differential { return {g[ds][dv], g[ds+1][dv], g[ds][dv+1]}; };
    return geometry(Differential(s, 1, 0), Differential(v, 0, 1), Differential(a[0], a[1]),
        Differential(a[1], a[2]), Differential(a[2], a[3]), entry(0, 0), entry(1, 0),
        entry(0, 1), entry(2, 0), entry(1, 1), entry(0, 2), mult, axial).residual_factor;
}
