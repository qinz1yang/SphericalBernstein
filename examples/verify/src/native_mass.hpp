#pragma once
#include "axial.hpp"
#include "decimal.hpp"
inline Box radial_primitive(Box square_radius,bool numerator) {
    Box power=square(square_radius)*root(square_radius);
    if(numerator) power=power*square_radius;
    const long degree=numerator?7:5;
#if AXIAL == 4
    return 2*power/Box(degree)-2*power*square_radius/Box(degree+2);
#else
    return 2*power/Box(degree)-4*power*square_radius/Box(degree+2)+2*power*square(square_radius)/Box(degree+4);
#endif
}

inline Box angular_primitive(Box angular,bool numerator) {
    Box value=2*root(angular);
    return numerator ? value*angular/Box(3) : value;
}

inline Box native_mass(Box left,Box right,Box bottom,Box top,bool numerator) {
    Box radial=radial_primitive(right,numerator)-radial_primitive(left,numerator);
    Box angular=angular_primitive(top,numerator)-angular_primitive(bottom,numerator);
    radial.lo=std::max(mpz_class(0),radial.lo);angular.lo=std::max(mpz_class(0),angular.lo);
    return radial*angular/Box(12);
}

inline const mpq_class& mass_tolerance() {
    static const mpq_class tolerance=[]() {
        const char* setting=std::getenv("MASS_TOL");
        mpq_class value=setting ? decimal_rational(setting) : mpq_class(0);
        if(value<0) throw std::invalid_argument("MASS_TOL must be nonnegative");
        return value;
    }();
    return tolerance;
}

inline bool mass_resolved(Box enclosure,Box left,Box right,Box bottom,Box top) {
    const mpq_class& tolerance=mass_tolerance();
    if(tolerance==0) return true;
    const Box budget=Box::rational(tolerance*tolerance)*(right-left)*(top-bottom)+Box(enclosure.hi,enclosure.hi)/Box(8);
    return enclosure.hi-enclosure.lo<=budget.lo;
}
