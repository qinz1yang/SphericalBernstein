#include <iostream>
#include "moving-chart.hpp"
#include "decimal.hpp"

struct Cover {
    fast_geometry::Source& source;
    std::array<double, 11> maxima{};
    long leaves = 0;

    void visit(Box radial, Box wall, int depth) {
        using namespace energy_interval;
        try {
            const auto values = source.enclose(radial, wall, midpoint(radial), midpoint(wall)).second;
            const std::array<double, 11> limits{2, 16, 8, 2, 16, 8, 25, 1, 4, 64, 64};
            auto next = maxima;
            for (size_t index = 0; index < limits.size(); ++index) {
                const double upper = values[index + 1].val().hi;
                if (!(upper >= 0 && upper < limits[index])) throw Unresolved{};
                next[index] = std::max(next[index], upper);
            }
            maxima = next;
            ++leaves;
            return;
        } catch (const Unresolved&) {}
        if (depth >= 44) throw std::runtime_error("Unresolved nonlinear geometry cell");
        const bool split_radial = depth < 4 || depth % 2 == 0;
        const auto coordinate = split_radial ? radial : wall;
        const auto mid = midpoint(coordinate);
        const Box low(coordinate.lo, mid.hi), high(mid.lo, coordinate.hi);
        visit(split_radial ? low : radial, split_radial ? wall : low, depth + 1);
        visit(split_radial ? high : radial, split_radial ? wall : high, depth + 1);
    }
};

int main(int argc, char** argv) try {
    using namespace energy_interval;
    if (argc != 4) return 2;
    const long low = decimal_natural(argv[1]), high = decimal_natural(argv[2]), denominator = decimal_natural(argv[3]);
    if (low < 0 || low > high || high > denominator || denominator <= 0) return 2;
    rounding();
    fast_geometry::slab = hull(ratio(low, denominator), ratio(high, denominator));
    fast_geometry::reference_d = midpoint(fast_geometry::slab);
    const Data data("tables/folded-base.model", "auxiliary/spline.model");
    fast_geometry::Source source(data, 5, false, "nodal");
    Cover cover{source};
    for (int row = 0; row < 32; ++row)
        for (int col = 0; col < 16; ++col)
            cover.visit(hull(ratio(row, 32), ratio(row + 1, 32)), hull(ratio(col, 64), ratio(col + 1, 64)), 0);
    if (std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW)) return 1;
    std::cout << low << ' ' << high << ' ' << denominator << ' ' << cover.leaves << std::hexfloat;
    for (auto value : cover.maxima) std::cout << ' ' << value;
    std::cout << '\n';
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
