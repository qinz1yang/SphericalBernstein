#pragma once
#include <limits>
// Axial dimension k of the representation Sym_0(3,R) + R^k + R. Compile with -DAXIAL=k (default 4).
// k = 4 gives the certificate for the nine-sphere, k = 6 the one for the eleven-sphere.
#ifndef AXIAL
#define AXIAL 4
#endif
static_assert(std::numeric_limits<long>::is_signed && std::numeric_limits<long>::digits >= 63,
              "signed long must have at least 64 bits");
static_assert(AXIAL == 4 || AXIAL == 6, "certificates exist for the axial dimensions 4 and 6");
#if AXIAL == 4
#define BASE_MODEL "data/fine-4.model"
#define POTENTIAL_CAP 4096
#define PAIR_CURVATURE 15
#else
#define BASE_MODEL "data/fine-6.model"
#define POTENTIAL_CAP 1024
#define PAIR_CURVATURE 17
#endif
