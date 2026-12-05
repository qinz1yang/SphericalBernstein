inline Box middle(Box value){mpz_class point=(value.lo+value.hi)>>1;return {point,point};}
inline Poly variable(Box box,int axis){
    Box center=middle(box);
    mpz_class half=(box-center).abs_upper();
#ifdef MOMENT_DISK
    mpz_class size=half;
#elif defined(GRADED_DISK)
    mpz_class size=(4*half+2)/3;
#else
    mpz_class size=2*half;
#endif
    if(size==0) throw Unresolved{};
    radii[0][axis]=Box(size,size);
#ifdef MOMENT_DISK
    for(int level=1;level<=4;++level)radii[level][axis]=radii[0][axis];
#elif defined(GRADED_DISK)
    for(int level=1;level<=4;++level)radii[level][axis]=15*radii[level-1][axis]/Box(16);
#else
    for(int level=1;level<=4;++level)radii[level][axis]=7*radii[level-1][axis]/Box(8);
#endif
    if(radii[4][axis].lo<half) throw Unresolved{};
    Poly out=center;
    set_linear(out,axis,size);
    return out;
}
inline Poly horner(const std::vector<Box>& coeff,const Poly& delta){
    Poly result=coeff.back();
    for(int slot=int(coeff.size())-2;slot>=0;--slot)result=result*delta+Poly(coeff[slot]);
    return result;
}
inline std::vector<Poly> profiles(const Source& input,const Poly& coord){
    Box center=constant_box(coord);
    Poly delta=coord-Poly(center);
    size_t size=0;
    for(auto& row:input.radial)size=std::max(size,row.size());
    std::vector<std::vector<Box>> basis(size,std::vector<Box>(size));
    basis[0][0]=1; basis[1][0]=2*center-1; basis[1][1]=2;
    for(size_t term=2;term<size;++term)for(size_t power=0;power<=term;++power){
        basis[term][power]=2*(2*center-1)*basis[term-1][power]-basis[term-2][power];
        if(power)basis[term][power]=basis[term][power]+4*basis[term-1][power-1];
    }
    std::vector<Poly> result;
    for(auto& row:input.radial){
        std::vector<Box> coeff(row.size());
        for(size_t term=0;term<row.size();++term)for(size_t power=0;power<=term;++power)
            coeff[power]=coeff[power]+row[term]*basis[term][power];
        result.push_back(horner(coeff,delta));
    }
    return result;
}
