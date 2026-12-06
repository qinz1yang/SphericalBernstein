#pragma once
#include <gmpxx.h>
#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include <string>

// Numbers in program arguments, environment settings and table fields are ASCII words read in base 10
// (hexadecimal only where a binary64 value is expected). Leading zeros do not change a value, and every
// range is checked on the full value before it is narrowed.
inline bool decimal_digits(const std::string& text) {
    return !text.empty() && text.find_first_not_of("0123456789")==std::string::npos;
}

inline long long decimal_integer(const std::string& text,long long low=-999999999999999999LL,long long high=999999999999999999LL) {
    const bool negative=!text.empty() && text[0]=='-';
    const std::string digits=negative?text.substr(1):text;
    if(!decimal_digits(digits)) throw std::runtime_error("Expected a decimal integer, got '"+text+"'");
    const auto first=digits.find_first_not_of('0');
    const std::string significant=first==std::string::npos?"0":digits.substr(first);
    if(significant.size()>18) throw std::runtime_error("Integer out of range: '"+text+"'");
    const long long value=negative?-std::stoll(significant):std::stoll(significant);
    if(value<low || value>high) throw std::runtime_error("Integer out of range: '"+text+"'");
    return value;
}

inline int decimal_int(const std::string& text,int low,int high) {
    return static_cast<int>(decimal_integer(text,low,high));
}

inline int decimal_natural(const std::string& text) {
    if(!text.empty() && text[0]=='-') throw std::runtime_error("Expected a decimal natural number, got '"+text+"'");
    return decimal_int(text,0,2147483647);
}

// p or p/q, optionally preceded by '-', with q>0.
inline mpq_class decimal_rational(const std::string& text) {
    const bool negative=!text.empty() && text[0]=='-';
    const std::string body=negative?text.substr(1):text;
    const auto slash=body.find('/');
    const std::string top=body.substr(0,slash),bottom=slash==std::string::npos?"1":body.substr(slash+1);
    if(!decimal_digits(top) || !decimal_digits(bottom)) throw std::runtime_error("Expected a decimal rational, got '"+text+"'");
    const mpz_class numerator(top,10),denominator(bottom,10);
    if(denominator==0) throw std::runtime_error("Zero denominator in '"+text+"'");
    mpq_class value(numerator,denominator);
    value.canonicalize();
    return negative?mpq_class(-value):value;
}

// 0x<hex>[.<hex>]p[+-]<decimal> with a decimal exponent between -4096 and 4096, denoting a finite binary64
// value exactly. The word is compared with the exact rational it denotes, so inexact, overflowing and
// underflowing words are rejected in every rounding mode.
inline double hexadecimal_double(const std::string& text) {
    auto hex=[](const std::string& part){return !part.empty() && part.find_first_not_of("0123456789abcdef")==std::string::npos;};
    const auto p=text.find('p');
    bool valid=text.rfind("0x",0)==0 && p!=std::string::npos;
    std::string whole,fraction,exponent;
    if(valid) {
        const std::string mantissa=text.substr(2,p-2);
        const auto dot=mantissa.find('.');
        whole=mantissa.substr(0,dot);
        fraction=dot==std::string::npos?"":mantissa.substr(dot+1);
        exponent=text.substr(p+1);
        const bool sign=!exponent.empty() && (exponent[0]=='+' || exponent[0]=='-');
        valid=hex(whole) && (dot==std::string::npos || hex(fraction)) && decimal_digits(sign?exponent.substr(1):exponent);
        if(sign && exponent[0]=='+') exponent=exponent.substr(1);
    }
    if(!valid) throw std::runtime_error("Expected a hexadecimal binary64 value, got '"+text+"'");
    const long long power=decimal_integer(exponent,-4096,4096)-4*static_cast<long long>(fraction.size());
    mpz_class numerator(whole+fraction,16),denominator(1);
    if(power>=0) mpz_mul_2exp(numerator.get_mpz_t(),numerator.get_mpz_t(),static_cast<mp_bitcnt_t>(power));
    else mpz_mul_2exp(denominator.get_mpz_t(),denominator.get_mpz_t(),static_cast<mp_bitcnt_t>(-power));
    mpq_class exact(numerator,denominator);
    exact.canonicalize();
    char* end=nullptr;
    const double value=std::strtod(text.c_str(),&end);
    if(end!=text.c_str()+text.size() || !std::isfinite(value) || mpq_class(value)!=exact)
        throw std::runtime_error("Not an exact binary64 value: '"+text+"'");
    return value;
}

inline std::string environment_word(const char* name) {
    const char* value=std::getenv(name);
    if(!value) throw std::runtime_error(std::string("Missing environment variable ")+name);
    return value;
}
