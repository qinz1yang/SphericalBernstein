#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

static void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

static double endpoint(std::string_view text) {
    bool negative = !text.empty() && text.front() == '-';
    if (negative) text.remove_prefix(1);
    require(text.size() >= 5 && text.substr(0,2) == "0x", "not a hexadecimal endpoint");
    text.remove_prefix(2);
    require(text.front() == '0' || text.front() == '1', "not a binary64 significand");
    uint64_t mantissa = text.front() - '0';
    text.remove_prefix(1);
    int digits = 0;
    if (!text.empty() && text.front() == '.') {
        text.remove_prefix(1);
        while (!text.empty() && text.front() != 'p') {
            char letter = text.front();
            int digit = letter >= 'a' && letter <= 'f' ? 10 + letter - 'a' : letter - '0';
            require(((letter >= '0' && letter <= '9') || (letter >= 'a' && letter <= 'f')) && ++digits <= 13, "invalid binary64 fraction");
            mantissa = 16 * mantissa + digit;
            text.remove_prefix(1);
        }
        require(digits != 0, "missing hex fraction");
    }
    require(!text.empty() && text.front() == 'p', "missing binary exponent");
    text.remove_prefix(1);
    bool below = false;
    if (!text.empty() && (text.front() == '+' || text.front() == '-')) { below = text.front() == '-'; text.remove_prefix(1); }
    require(!text.empty() && text.front() >= '0' && text.front() <= '9', "invalid binary exponent");
    int exponent = 0;
    auto parsed = std::from_chars(text.data(), text.data()+text.size(), exponent);
    require(parsed.ec == std::errc{} && parsed.ptr == text.data()+text.size() && exponent <= 2048, "invalid binary exponent");
    if (below) exponent = -exponent;
    if (!mantissa) return 0;
    exponent -= 4 * digits;
    require(exponent + __builtin_ctzll(mantissa) >= -1074 && exponent + 63 - __builtin_clzll(mantissa) <= 1023, "unrepresentable dyadic");
    double value = std::ldexp(static_cast<double>(mantissa), exponent);
    return negative ? -value : value;
}

struct Checker {
    std::ifstream input;
    std::string mode, line;
    std::array<double,4> rectangle;
    double lower=0, upper=0, robin=0, mass=0;
    bool active=false, complete=false;
    unsigned long active_count=0, separated_count=0;

    void read() {
        require(static_cast<bool>(std::getline(input,line)), "cover truncated");
        complete = line == "complete";
        if (complete) return;
        std::string_view rest(line);
        auto token = [&] {
            auto end = rest.find(' ');
            auto field = rest.substr(0,end);
            require(!field.empty(), "missing cover field");
            rest.remove_prefix(end == rest.npos ? rest.size() : end+1);
            return field;
        };
        for (double& bound : rectangle) bound = endpoint(token());
        auto flag = token();
        require(flag == "0" || flag == "1", "invalid activity flag");
        active = flag == "1";
        lower=endpoint(token()); upper=endpoint(token()); robin=endpoint(token()); mass=endpoint(token());
        require(rest.empty() && lower <= upper, "invalid cover row");
    }

    void visit(double left,double right,double bottom,double top,int depth) {
        require(!complete, "missing part of square");
        if (rectangle != std::array<double,4>{left,right,bottom,top}) {
            require(depth < 30 && left <= rectangle[0] && rectangle[0] < rectangle[1] && rectangle[1] <= right &&
                    bottom <= rectangle[2] && rectangle[2] < rectangle[3] && rectangle[3] <= top, "box does not tile its parent");
            if (depth % 2 == 0) {
                double middle=(left+right)/2;
                visit(left,middle,bottom,top,depth+1); visit(middle,right,bottom,top,depth+1);
            } else {
                double middle=(bottom+top)/2;
                visit(left,right,bottom,middle,depth+1); visit(left,right,middle,top,depth+1);
            }
            return;
        }
        if (active) {
            require(lower > 1 && mass > 0 && robin > (mode == "axial" ? -32 : -2), "active margin, area, or Robin bound");
            ++active_count;
        } else {
            require(mode != "core" && (mode == "axial" ? lower > 0 : upper < 0), "not strictly outside collar");
            ++separated_count;
        }
        read();
    }
};

int main(int argc, char** argv) try {
    require(argc == 3, "expected mode and cover");
    Checker checker{std::ifstream(argv[2]),argv[1]};
    require(checker.mode == "axial" || checker.mode == "binding" || checker.mode == "core", "unknown mode");
    checker.read(); checker.visit(0,1,0,1,0);
    require(checker.complete && checker.input.peek() == std::char_traits<char>::eof() && !checker.input.bad() && checker.active_count &&
            (checker.mode == "core" || checker.separated_count), "incomplete or extra cover data");
    std::cout << "active=" << checker.active_count << " separated=" << checker.separated_count << '\n';
    return 0;
} catch(const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
