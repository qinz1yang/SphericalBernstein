#pragma once
#include "axial.hpp"
#include "profiles.hpp"

inline bool positive(const Interval& value) {return value.lo>0;}
inline void floor_potential(Interval& value) {value.lo=std::max(value.lo,Interval(AXIAL+4).lo);}

struct Coefficients {
    Interval mass, potential, bb, bd, dd, elliptic, cov_bb, cov_bd, cov_dd;
};

template<class Interval, class JetType, class AngularType, class Result>
inline Result evaluate_coefficients(const Interval& s, const Interval& v, const JetType& profile, const AngularType& jet) {
    const Interval height=profile[0], as=profile[1], ass=profile[2];
    const Interval shift=jet[0][0], gs=jet[1][0], gv=jet[0][1];
    const Interval gss=jet[2][0], gsv=jet[1][1], gvv=jet[0][2];
    const auto axial_sq = Interval(1) - s;
    const auto focal_sq = Interval(1) - v;
    const auto parity = Interval(1) - 2 * v;
    const auto product_sq = v * focal_sq;
    const auto s_sq = square(s);
    const auto shift_sq = square(shift);
    const auto q_sq = product_sq * shift_sq;
    const auto denom = Interval(1) + q_sq;
    const auto q_delta = 3 * parity * shift + 6 * product_sq * gv;
    const auto theta_d = Interval(1) + q_delta / denom;
    const auto theta_b = 2 * gs / denom;
    const auto theta_bb = (4 * s * axial_sq * gss + 2 * (Interval(1) - 2 * s) * gs
        - 4 * product_sq * shift * s * axial_sq * theta_b * gs) / denom;
    const auto theta_bd = (6 * parity * gs + 12 * product_sq * gsv
        - 2 * product_sq * shift * theta_b * q_delta) / denom;
    const auto theta_dd = (-36 * shift + 54 * parity * gv + 36 * product_sq * gvv
        - 2 * shift * square(q_delta) / denom) / denom;

    const auto height_b = 3 * height + 2 * s * as;
    const auto length_sq = Interval(1) + s * s_sq * v * square(height);
    const auto normal_b = Interval(0) - height_b * theta_d + 3 * s * focal_sq * height * theta_b;
    const auto normal_base = (Interval(0) - s * height) * theta_d;
    const auto normal_rad = normal_base + axial_sq * normal_b;
    const auto normal_axial = normal_base - s * normal_b;
    const auto normal_sq = length_sq * square(theta_d) + 9 * s_sq * focal_sq * square(height)
        + axial_sq * v * s_sq * square(normal_b);
    const auto focal = Interval(1) - 3 * v * shift + product_sq * shift_sq * (v * shift - 3);
    const auto sin_triple = Interval(1) - 3 * q_sq + focal_sq * shift * (Interval(3) - q_sq);
    if (!positive(focal) || !positive(normal_sq)) throw Unresolved{};
    const auto metric_bb = Interval(1) + s_sq * axial_sq * v *
        (focal_sq * square(theta_b) + square(height_b) / length_sq);
    const auto metric_bd = s * theta_b * theta_d + 3 * s_sq * height_b * height / length_sq;
    const auto metric_dd = square(theta_d) + 9 * s_sq * focal_sq * square(height) / length_sq;
    const auto second_bb = Interval(0) - normal_base - s_sq * axial_sq * product_sq * square(theta_b) * normal_rad
        - 3 * s * focal_sq * height * (2 * axial_sq * theta_b + theta_bb)
        + ((Interval(0) - s * height_b) + 2 * axial_sq * (3 * height + s * (7 * as + 2 * s * ass))) * theta_d;
    const auto second_bd = (Interval(0) - s * v * theta_b) * theta_d * normal_rad
        - 3 * height * (theta_d + s * theta_bd) + 3 * height_b * theta_d;
    const auto second_dd = (Interval(0) - square(theta_d)) * normal_rad
        - 3 * focal_sq * height * theta_dd - 9 * height * theta_d;
    const auto inverse_det = length_sq / normal_sq;
    const auto trace_factor = inverse_det * (metric_dd * second_bb + metric_bb * second_dd
        - 2 * axial_sq * focal_sq * metric_bd * second_bd);
    const auto section = inverse_det * s * (v * square(trace_factor)
        - 2 * inverse_det * (v * second_bb * second_dd - axial_sq * focal_sq * square(second_bd)));
    const auto roots = inverse_det * s * (3 * v * square(normal_rad)
        + 18 * v * normal_rad * height * sin_triple / focal
        + 9 * square(height) * (9 * square(denom) * denom / square(focal) - 3 * focal_sq));
    const auto axial = (AXIAL-1) * inverse_det * s * v * square(normal_axial);
    auto potential = (AXIAL+4) + section + roots + axial;
    floor_potential(potential);
#if AXIAL == 4
    const auto mass = focal * root(normal_sq) / (denom * root(denom) * square(square(length_sq)) * root(length_sq));
#else
    const auto mass = focal * root(normal_sq) / (denom * root(denom) * square(square(length_sq)) * length_sq * root(length_sq));
#endif
    const auto scale = mass * length_sq * inverse_det;
    return {mass, potential, scale * metric_dd, -scale * metric_bd, scale * metric_bb,
            mass * length_sq / (metric_bb + metric_dd), metric_bb/(mass*length_sq),
            metric_bd/(mass*length_sq),metric_dd/(mass*length_sq)};
}

inline Coefficients coefficients(const Interval& s, const Interval& v, const Jet& profile, const AngularJet& jet) {
    return evaluate_coefficients<Interval,Jet,AngularJet,Coefficients>(s,v,profile,jet);
}
