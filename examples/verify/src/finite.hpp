#pragma once
#include <cfenv>
#include <cstdio>
#include <cstdlib>

struct FiniteAudit {
    FiniteAudit() {
        if (std::feclearexcept(FE_ALL_EXCEPT) != 0) std::abort();
        if (std::atexit([] {
            if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) std::abort();
            std::fputs("finite arithmetic check passed\n", stderr);
        }) != 0) std::abort();
    }
};
inline FiniteAudit finite_audit;
