#pragma once

#include "interval-slice.hpp"

namespace energy_interval {
inline Box midpoint(Box value) {
    const mpz_class center = (value.lo + value.hi) / 2;
    return {center, center};
}

}
