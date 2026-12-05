inline Series major(Series value) {
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) {
        auto& entry=value.term[row][col];
        entry=Box(std::max(-entry.lo,entry.hi));
    }
    return value;
}
inline Series ellipse;
inline int bound_exp;
inline void capture(Series radius,Series angle,const Series& correction,Series first,Series second,Series third,Series fourth,Series nfirst,Series nsecond,Series nthird,Series nfourth) {
    const int previous=order;
    order=2;
    radius=major(radius); angle=major(angle);
    auto argument=radius*radius*radius*angle*correction*correction;
    argument.term[0][0]=0;
    auto trig=(Series(1)+argument+argument*argument)*Series(2);
    std::array<Series,4> bases{first,second,third,fourth}, normals{nfirst,nsecond,nthird,nfourth};
    double sizes[3]={1,1,1};
    for(int index=0;index<4;++index) {
        const auto value=(major(bases[index])+major(normals[index])*correction)*trig;
        for(int row=0;row<=2;++row) for(int col=0;row+col<=2;++col)
            sizes[row+col]=std::max(sizes[row+col],value.term[row][col].hi);
    }
    const auto exponent=[](double value) { int exp; if(!std::isfinite(value)) throw Unresolved{}; std::frexp(value,&exp); return exp; };
    int size=exponent(sizes[0]);
    int length=std::max({0,exponent(sizes[1])-size,(exponent(sizes[2])-size+1)/2});
    bound_exp=44+12*size+6*length;
    order=previous;
}
