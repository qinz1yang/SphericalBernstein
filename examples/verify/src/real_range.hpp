#pragma once

namespace disk {
using Matrix=std::array<std::array<Box,degree+1>,degree+1>;
inline Matrix local_chebyshev(int cell,int divisions){
    Matrix matrix{};
    matrix[0][0]=1;
    Box offset=Box(2*cell+1-divisions)/Box(divisions),half=Box(1)/Box(2*divisions);
    for(int power=1;power<=degree;++power)for(int mode=0;mode<=power;++mode){
        Box value=offset*matrix[power-1][mode];
        if(mode)value=value+half*matrix[power-1][mode-1];
        if(mode==1)value=value+half*matrix[power-1][0];
        if(mode<degree)value=value+half*matrix[power-1][mode+1];
        matrix[power][mode]=value;
    }
    return matrix;
}
struct Weight {double point=0,error=0;};
using Weights=std::array<std::array<Weight,degree+1>,degree+1>;
inline const std::vector<Weights>& weights_for(int divisions){
    static std::map<int,std::vector<Weights>> saved;
    auto& batch=saved[divisions];
    if(!batch.empty())return batch;
    for(int cell=0;cell<divisions;++cell){
        auto values=local_chebyshev(cell,divisions);
        Weights table{};
        for(int power=0;power<=degree;++power)for(int mode=0;mode<=power;++mode){
            const Box& value=values[power][mode];
            double point=dyadic((value.lo+value.hi)>>1);
            table[power][mode]={point,upper_dyadic((value-exact(point)).abs_upper())};
        }
        batch.push_back(table);
    }
    return batch;
}
inline double real_norm(const Poly& value,int divisions){
    const auto& tables=weights_for(divisions);
    double result=0;
    for(const auto& radial:tables){
        std::array<std::array<double,degree+1>,degree+1> intermediate{};
        double first_loss=0,first_mass=0;
        for(int total=0;total<=degree;++total)for(int row=0;row<=total;++row){
            double coefficient=value.coef[index(total,row)];
            for(int mode=0;mode<=row;++mode){
                const auto& scale=radial[row][mode];
                intermediate[mode][total-row]+=coefficient*scale.point;
                first_mass+=std::abs(coefficient)*std::abs(scale.point);
                first_loss+=std::abs(coefficient)*scale.error;
            }
        }
        first_loss+=0x1p-45*first_mass+tiny;
        for(const auto& angle:tables){
            double norm=0,second_loss=0,second_mass=0;
            for(int row=0;row<=degree;++row){
                std::array<double,degree+1> local{};
                for(int power=0;power<=degree-row;++power){
                    double coefficient=intermediate[row][power];
                    for(int mode=0;mode<=power;++mode){
                        const auto& scale=angle[power][mode];
                        local[mode]+=coefficient*scale.point;
                        second_mass+=std::abs(coefficient)*std::abs(scale.point);
                        second_loss+=std::abs(coefficient)*scale.error;
                    }
                }
                for(auto entry:local)norm+=std::abs(entry);
            }
            norm+=first_loss+second_loss+0x1p-45*second_mass+tiny;
            if(!std::isfinite(norm))throw Unresolved{};
            result=std::max(result,norm);
        }
    }
    return result+value.loss[0];
}
inline Box requested_range(const Poly& value,Box previous,Box factor_limit){
    double before=upper_dyadic(previous.abs_upper());
    if(before<=dyadic(factor_limit.lo))return previous;
    for(int divisions:{1,2,4,8}){
        double bound=real_norm(value,divisions);
        Box radius=exact(bound);
        previous=Box::intersect(previous,Box(-radius.hi,radius.hi));
        if(previous.abs_upper()<=factor_limit.lo || value.loss[0]>upper_dyadic(factor_limit.hi))break;
    }
    return previous;
}
}
