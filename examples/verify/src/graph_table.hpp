#pragma once
#include "axial.hpp"
#include "binary.hpp"
#include <iostream>

using Changes=std::array<Binary,8>;
inline Binary joined(Binary left,Binary right) {return {std::min(left.lo,right.lo),std::max(left.hi,right.hi)};}
struct Table {
    static constexpr int radial=256,angular=64,scale=1048576;
    std::vector<Changes> data;
    explicit Table(const std::string& path):data(radial*angular) {
        std::ifstream stream(path);
        for(int row=0;row<radial;++row) for(int col=0;col<angular;++col) {
            int first,second;
            if(!(stream>>first>>second) || first!=row || second!=col) throw std::runtime_error("table coverage");
            for(auto& value:data[row*angular+col]) {
                long long low,high;
                if(!(stream>>low>>high) || low>high || low < -(1LL<<50) || high>(1LL<<50)) throw std::runtime_error("table endpoints");
                value=Binary(double(low)/scale,double(high)/scale);
            }
        }
        std::string token;if(stream>>token) throw std::runtime_error("trailing table");
    }
    Changes at(Binary u,Binary v) const {
        auto bounds=[](Binary range,int size){
            const int first=std::clamp(int(std::floor(range.lo*size)),0,size-1);
            const int last=std::clamp(int(std::ceil(range.hi*size))-1,0,size-1);
            return std::pair(first,std::max(first,last));
        };
        auto [a,b]=bounds(u,radial);auto [c,d]=bounds(v,angular);
        Changes result=data[a*angular+c];
        for(int row=a;row<=b;++row) for(int col=c;col<=d;++col) for(int index=0;index<8;++index) result[index]=joined(result[index],data[row*angular+col][index]);
        return result;
    }
    void apply(BinaryCoefficients& coefficients,Binary u,Binary v) const {
        auto change=at(u,v);coefficients.mass=coefficients.mass*(1+change[0]);
        coefficients.potential=coefficients.potential+change[1];
        coefficients.potential.lo=std::max(double(AXIAL+4),coefficients.potential.lo);
        coefficients.bb=coefficients.bb+change[2];coefficients.bd=coefficients.bd+change[3];coefficients.dd=coefficients.dd+change[4];
        coefficients.cov_bb=coefficients.cov_bb+change[5];coefficients.cov_bd=coefficients.cov_bd+change[6];coefficients.cov_dd=coefficients.cov_dd+change[7];
    }
};
