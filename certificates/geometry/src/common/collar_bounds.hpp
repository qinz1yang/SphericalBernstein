#pragma once
#include "series.hpp"

namespace collar_bounds {
inline Box both(const Box& left,const Box& right) {
    return {std::min(left.lo,right.lo),std::max(left.hi,right.hi)};
}

inline Box negative_exponential(Box argument) {
    unsigned squarings=0;
    while(argument.hi>Box(1).hi) {argument=argument/Box(2);++squarings;}
    Box term=1,value=1;
    for(unsigned index=1;;++index) {
        term=term*argument/Box(index);
        Box next=index%2 ? value-term : value+term;
        if(term.hi<=1) {value=both(value,next);break;}
        value=next;
    }
    value=Box::intersect(value,Box::hull(0,1));
    while(squarings--) value=square(value);
    return value;
}

inline Box weighted_exponential(Box argument,unsigned degree) {
    if(argument.lo>=Box(1024+4*Box::bits).hi) return {0,1};
    Box value=negative_exponential(argument);
    for(unsigned power=0;power<degree;++power) value=value*argument;
    return value;
}

inline Box monomial(Box coordinate,unsigned degree) {
    if(coordinate.hi<=0) return 0;
    const auto inverse=[](const mpz_class& numerator){return Box(1)/Box(numerator,numerator);};
    Box left=inverse(coordinate.hi);
    Box range=weighted_exponential(left,degree);
    if(coordinate.lo<=0) range=both(range,0);
    else range=both(range,weighted_exponential(inverse(coordinate.lo),degree));
    const Box critical(degree);
    if(left.lo<=critical.hi && (coordinate.lo<=0 || inverse(coordinate.lo).hi>=critical.lo))
        range=both(range,weighted_exponential(critical,degree));
    return range;
}

inline Series bump(const Series& coordinate) {
    if(coordinate.val().hi<=0) return 0;
    std::vector<Box> moments;
    for(int power=0;power<=2*order;++power) moments.push_back(monomial(coordinate.val(),power));
    std::vector<Box> polynomial{1},jets;
    for(int deriv=0;deriv<=order;++deriv) {
        Box value;
        for(size_t power=0;power<polynomial.size();++power) value=value+moments[power]*polynomial[power];
        jets.push_back(value);
        std::vector<Box> next(polynomial.size()+2);
        for(size_t power=0;power<polynomial.size();++power) {
            next[power+2]=next[power+2]+polynomial[power];
            next[power+1]=next[power+1]-long(power)*polynomial[power];
        }
        for(auto& coefficient:next) coefficient=coefficient/Box(deriv+1);
        polynomial=std::move(next);
    }
    return compose_series(coordinate,jets);
}

inline Series cutoff(const Series& coordinate) {
    auto left=bump(coordinate),right=bump(1-coordinate);
    auto denominator=left+right;
    denominator.term[0][0].lo=std::max(denominator.term[0][0].lo,(Box(1)/Box(9)).lo);
    auto result=left/denominator;
    result.term[0][0]=Box::intersect(result.val(),Box::hull(0,1));
    return result;
}
}
