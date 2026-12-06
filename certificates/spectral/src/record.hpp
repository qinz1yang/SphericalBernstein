#pragma once
#include <cstdlib>
#include <fstream>
#include <limits>

namespace case_record {
static_assert(sizeof(double) == 8 && std::numeric_limits<double>::is_iec559);
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__);

// The binary record goes to RECORD_PATH; without that setting (the standalone matrix checker) nothing is recorded.
// The spectral driver always sets it and compares the record with its expected digest. Every program that
// records closes the stream before it reports success; a failed write or close throws.
inline std::ofstream* output() {
    static std::ofstream stream;
    static const bool active = [] {
        const char* path = std::getenv("RECORD_PATH");
        if (!path) return false;
        stream.exceptions(std::ios::failbit | std::ios::badbit);
        stream.open(path, std::ios::binary);
        return true;
    }();
    return active ? &stream : nullptr;
}

inline void number(double value) {
    if (!std::isfinite(value)) throw std::runtime_error("Nonfinite certificate value");
    if (auto* stream = output()) stream->write(reinterpret_cast<const char*>(&value), sizeof value);
}

inline void box(Binary interval) {
    if (!(interval.lo <= interval.hi)) throw std::runtime_error("Reversed certificate interval");
    number(interval.lo);
    number(interval.hi);
}

template<class Matrix>
void block(const Matrix& values) {
    for (int row = 0; row < 4; ++row)
        for (int col = row; col < 4; ++col) box(values[row][col]);
}
}
