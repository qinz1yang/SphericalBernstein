#pragma once
#include <fstream>
#include <limits>

namespace case_record {
static_assert(sizeof(double) == 8 && std::numeric_limits<double>::is_iec559);
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__);

inline std::ofstream& output() {
    static std::ofstream stream = [] {
        std::ofstream file;
        file.exceptions(std::ios::failbit | std::ios::badbit);
        file.open(std::getenv("RECORD_PATH"), std::ios::binary);
        return file;
    }();
    return stream;
}

inline void number(double value) {
    if (!std::isfinite(value)) throw std::runtime_error("Nonfinite certificate value");
    output().write(reinterpret_cast<const char*>(&value), sizeof value);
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
