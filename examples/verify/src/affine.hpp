#pragma once
#include "binary.hpp"

inline Binary symmetric(Binary value) {
    const double bound=std::max(-value.lo,value.hi);
    return {-bound,bound};
}


inline Binary enclosure(Binary value) {return value;}
