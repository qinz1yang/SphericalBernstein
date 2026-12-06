#pragma once
#include <cfenv>
#include <cstdio>
#include <cstdlib>

struct FiniteAudit {
    FiniteAudit() {
        // Exit status 3, whatever the program returned, when the final audit finds an invalid operation,
        // a division by zero or an overflow.
        if (std::feclearexcept(FE_ALL_EXCEPT) != 0 || std::atexit([] {
            if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) {
                std::fputs("floating-point exception in the final arithmetic audit\n", stderr);
                std::_Exit(3);
            }
            std::fputs("finite arithmetic check passed\n", stderr);
        }) != 0) {
            std::fputs("cannot install the final arithmetic audit\n", stderr);
            std::_Exit(3);
        }
    }
};
inline FiniteAudit finite_audit;
