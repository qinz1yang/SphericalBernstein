struct Series {
    Fixed coef[5][5]{};
    Series(long value=0){coef[0][0]=Fixed(value);}
    Series(Fixed value){coef[0][0]=value;}
    Fixed val() const{return coef[0][0];}
};
int order=4;
Series operator-(Series value){
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) value.coef[row][col]=-value.coef[row][col];
    return value;
}
Series operator+(Series left,const Series& right){
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) left.coef[row][col]=left.coef[row][col]+right.coef[row][col];
    return left;
}
Series operator-(Series left,const Series& right){return left+(-right);}
Series operator*(const Series& left,const Series& right){
    Series result;
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col){
        auto first=left.coef[row][col];
        if(!first.lo && !first.hi) continue;
        for(int rr=0;rr<=order-row-col;++rr) for(int cc=0;cc<=order-row-col-rr;++cc){
            auto second=right.coef[rr][cc];
            if(!second.lo && !second.hi) continue;
            auto& value=result.coef[row+rr][col+cc];value=value+first*second;
        }
    }
    return result;
}
Series sq(const Series& value){auto result=value*value;result.coef[0][0]=square(value.val());return result;}
Series derivative(const Series& value,int axis){
    Series result;
    for(int row=0;row<4;++row) for(int col=0;col<4-row;++col)
        result.coef[row][col]=Fixed(axis?col+1:row+1)*value.coef[row+!axis][col+axis];
    return result;
}
Series ds(const Series& value){return derivative(value,0);}
Series dv(const Series& value){return derivative(value,1);}
Series compose(Series input,const std::array<Fixed,5>& weights){
    input.coef[0][0]=0;
    Series result=weights[order];
    for(int index=order-1;index>=0;--index) result=result*input+Series(weights[index]);
    return result;
}
Series power(const Series& value,int exponent){
    Fixed center=value.val();
    std::array<Fixed,5> weights;
    weights[0]=Fixed(1)/(exponent==-1?root(center):center);
    for(int index=1;index<=order;++index) weights[index]=weights[index-1]*Fixed(exponent-2*(index-1))/(Fixed(2*index)*center);
    return compose(value,weights);
}
Series operator/(const Series& left,const Series& right){return left*power(right,-2);}
