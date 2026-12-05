#pragma once
#include "affine.hpp"

struct Quadratic {
    using Linear=std::array<Binary,2>;
    using Second=std::array<Binary,3>;
    Binary center;
    Linear first{};
    Second second{};
    Binary error,range;
    Quadratic(int number=0):center(number),range(number) {}
    Quadratic(Binary number):center(number),range(number) {}
    Quadratic(Binary origin,Linear gradient,Second hessian,Binary remainder,Binary natural)
        :center(origin),first(gradient),second(hessian),error(remainder),
         range(intersect(natural,center+linear_range()+second_range()+error)) {}
    Binary linear_range() const {return symmetric(first[0])+symmetric(first[1]);}
    static Binary even_range(Second terms) {return Binary(0,1)*terms[0]+Binary(0,1)*terms[2]+symmetric(terms[1]);}
    Binary second_range() const {return even_range(second);}
    Binary variation() const {return intersect(range-center,linear_range()+second_range()+error);}
    static Second product(Linear left,Linear right) {
        return {left[0]*right[0],left[0]*right[1]+left[1]*right[0],left[1]*right[1]};
    }
    friend Quadratic operator-(const Quadratic& value) {
        return {-value.center,{-value.first[0],-value.first[1]},
                {-value.second[0],-value.second[1],-value.second[2]},-value.error,-value.range};
    }
    friend Quadratic operator+(const Quadratic& left,const Quadratic& right) {
        return {left.center+right.center,{left.first[0]+right.first[0],left.first[1]+right.first[1]},
                {left.second[0]+right.second[0],left.second[1]+right.second[1],left.second[2]+right.second[2]},
                left.error+right.error,left.range+right.range};
    }
    friend Quadratic operator-(const Quadratic& left,const Quadratic& right) {return left+(-right);}
    friend Quadratic operator*(const Quadratic& left,const Quadratic& right) {
        Linear first;
        Second second=product(left.first,right.first);
        for(int index=0;index<2;++index) first[index]=left.center*right.first[index]+left.first[index]*right.center;
        for(int index=0;index<3;++index) second[index]=second[index]+left.center*right.second[index]+left.second[index]*right.center;
        Binary remainder=left.center*right.error+left.error*right.center
            +(left.second_range()+left.error)*right.variation()+left.linear_range()*(right.second_range()+right.error);
        return {left.center*right.center,first,second,remainder,left.range*right.range};
    }
    friend Quadratic square(const Quadratic& value) {
        auto result=value*value;
        result.range=intersect(result.range,square(value.range));
        return result;
    }
    friend Quadratic operator/(const Quadratic& left,const Quadratic& right) {
        const Binary center=left.center/right.center;
        Linear first;
        for(int index=0;index<2;++index) first[index]=(left.first[index]-center*right.first[index])/right.center;
        Second second=product(right.first,first);
        for(int index=0;index<3;++index) second[index]=(left.second[index]-center*right.second[index]-second[index])/right.center;
        auto linear=symmetric(first[0])+symmetric(first[1]);
        auto quad=even_range(second);
        auto remainder=(left.error-right.error*center-(right.second_range()+right.error)*linear-right.variation()*quad)/right.range;
        return {center,first,second,remainder,left.range/right.range};
    }
    friend Quadratic root(const Quadratic& value) {
        Binary center=root(value.center),natural=root(value.range);
        Linear first={value.first[0]/(2*center),value.first[1]/(2*center)};
        Second second=product(first,first);
        for(int index=0;index<3;++index) second[index]=(value.second[index]-second[index])/(2*center);
        auto linear=symmetric(first[0])+symmetric(first[1]);
        auto quad=even_range(second);
        auto remainder=(value.error-2*linear*quad-square(quad))/(natural+center+linear+quad);
        return {center,first,second,remainder,natural};
    }
};
inline Binary enclosure(const Quadratic& value) {return value.range;}
