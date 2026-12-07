class FullField {
    static constexpr int bands=96, pieces=512, degree=13, rows=pieces+degree;
    using Modes=std::array<Box,bands>;
    using Jets=std::array<Modes,input_order+1>;
    int derivatives;
    std::vector<std::unique_ptr<FullField>> modes;
    std::vector<Box> weights;
    ::Box tau;
    std::vector<::Box> grid;
    std::array<std::vector<Modes>,input_order+1> net;
    std::map<Key,Jets> radial_cache,angular_cache;
    static constexpr int extra=5;
    using Bounds=std::array<Box,input_order+extra+1>;
    std::array<Bounds,bands> endpoint{};

    static Box hull(Box left,Box right) {
        return {std::min(left.lo,right.lo),std::max(left.hi,right.hi)};
    }

    const Jets& radial(::Box domain) {
        Key key{domain.lo,domain.hi};
        if(auto found=radial_cache.find(key);found!=radial_cache.end()) return found->second;
        ::order=derivatives;
        ::Series radius=domain;
        radius.term[1][0]=1;
        auto denom=::Series(tau)+(1-::Series(tau))*radius;
        auto stretch=radius/denom;
        const auto limits=Profiles::map_range(domain,tau);
        stretch.term[0][0]=0;
        auto factor=::power(denom,-1);
        factor=factor*::sq(factor);
        std::array<Line,input_order+1> coefficient;
        for(int deriv=0;deriv<=derivatives;++deriv) {
            coefficient[deriv]=row_line(factor,derivatives,false);
            factor=factor*stretch;
        }
        Jets raw{},result{};
        bool first=true;
        for(int span=0;span<pieces;++span) {
            const int knot=span+degree;
            if(grid[knot+1].hi<limits.lo || grid[knot].lo>limits.hi) continue;
            const ::Box section=::Box::intersect(limits,energy_interval::hull(grid[knot],grid[knot+1]));
            const Box point(section);
            std::array<Box,degree+1> weight{};
            weight[0]=1;
            for(int level=1;level<=degree;++level) {
                Box carry;
                for(int slot=0;slot<level;++slot) {
                    const Box low(grid[knot+slot+1-level]),high(grid[knot+slot+1]);
                    const auto fraction=intersect((point-low)/(high-low),Box(0,1));
                    const auto saved=weight[slot];
                    weight[slot]=intersect(carry+(1-fraction)*saved,Box(0,1));
                    carry=fraction*saved;
                }
                weight[level]=carry;
                const int deriv=degree-level;
                if(deriv>derivatives) continue;
                for(int band=0;band<bands;++band) {
                    const Box center(net[deriv][span+level/2][band].lo);
                    Box value=center,bound=net[deriv][span][band];
                    for(int slot=0;slot<=level;++slot) {
                        auto control=net[deriv][span+slot][band];
                        value=value+weight[slot]*(control-center);
                        bound=hull(bound,control);
                    }
                    value=intersect(value,bound);
                    raw[deriv][band]=first?value:hull(raw[deriv][band],value);
                }
            }
            first=false;
        }
        if(first) throw std::runtime_error("Full field span missing");
        for(int deriv=0;deriv<=derivatives;++deriv) for(int band=0;band<bands;++band)
            for(int term=0;term<=deriv;++term)
                result[deriv][band]=result[deriv][band]+coefficient[term][deriv]*raw[term][band];
        return radial_cache.emplace(std::move(key),result).first->second;
    }

    const Jets& angular(::Box domain) {
        Key key{domain.lo,domain.hi};
        if(auto found=angular_cache.find(key);found!=angular_cache.end()) return found->second;
        const auto center=energy_interval::midpoint(domain);
        const Box delta(domain-center);
        const int cutoff=derivatives+extra;
        std::array<std::array<::Box,input_order+extra+1>,bands> point{};
        point[0][0]=1; point[1][0]=2*center-1; point[1][1]=2;
        for(int mode=2;mode<bands;++mode) for(int term=0;term<=std::min(cutoff,mode);++term) {
            point[mode][term]=2*(2*center-1)*point[mode-1][term]-point[mode-2][term];
            if(term) point[mode][term]=point[mode][term]+4*point[mode-1][term-1];
        }
        Jets result{};
        for(int mode=0;mode<bands;++mode) for(int deriv=0;deriv<=std::min(mode,derivatives);++deriv) {
            const int last=std::min(cutoff,mode);
            Box value;
            long choose=1;
            for(int term=1;term<=deriv;++term) choose=choose*(last+1-term)/term;
            for(int term=last;term>=deriv;--term) {
                const double limit=endpoint[mode][term].hi;
                const auto jet=term==cutoff ? Box(-limit,limit) : intersect(Box(point[mode][term]),Box(-limit,limit));
                value=value*delta+Box(choose)*jet;
                if(term) choose=choose*(term-deriv)/term;
            }
            const auto maximum=endpoint[mode][deriv].hi;
            result[deriv][mode]=intersect(value,Box(-maximum,maximum));
        }
        return angular_cache.emplace(std::move(key),result).first->second;
    }

public:
    explicit FullField(int deriv,const std::string& path,int parameter_mode):derivatives(deriv) {
        std::ifstream input(path);
        std::string tag;
        int spans,stored_degree,modes;
        if(!(input>>tag>>spans>>stored_degree>>modes) || tag!="CARTAN_BAND_FULL_Q1" || spans!=pieces || stored_degree!=degree || modes!=bands)
            throw std::runtime_error("Full field header");
        tau=read_wide(input);
        std::array<Box,2*bands> binom{};
        binom[0]=1;
        for(int index=1;index<2*bands;++index) binom[index]=binom[index-1]*(2*index-1)/(2*index);
        net[0].resize(rows);
        static const auto bytes=[] {
            std::ifstream file("records/transform.bin",std::ios::binary);
            std::vector<char> bytes(49096*31*36);
            if(!file.read(bytes.data(),bytes.size()) || file.peek()!=EOF) throw std::runtime_error("Control table size");
            // The trigonometric majorants of the envelopes need |Im f| <= 501/1024 on the parameter ellipse
            // (Step 7 of the exposition). As angle_bound in model.py: per parameter mode the largest |center|+radius
            // of each band, summed over bands, weighted by (4^m-4^-m)/2 and summed over modes, in units of 2^-192.
            std::array<mpz_class,31> sums{};
            int row=0;
            for(int band=0;band<96;++band) {
                std::array<mpz_class,31> peaks{};
                for(int count=525-std::min(3*band,14);count>0;--count,++row) for(int mode=0;mode<31;++mode) {
                    const auto* entry=reinterpret_cast<const unsigned char*>(bytes.data())+36*(31*row+mode);
                    mpz_class center,error;
                    mpz_import(center.get_mpz_t(),32,-1,1,0,0,entry);
                    if(entry[31]&128) center-=mpz_class(1)<<256;
                    mpz_import(error.get_mpz_t(),4,-1,1,0,0,entry+32);
                    const mpz_class size=abs(center)+error;
                    if(size>peaks[mode]) peaks[mode]=size;
                }
                for(int mode=0;mode<31;++mode) sums[mode]+=peaks[mode];
            }
            if(row!=49096) throw std::runtime_error("Control count");
            mpz_class total=0;
            for(int mode=0;mode<31;++mode) total+=sums[mode]*((mpz_class(1)<<(2*(mode+30)))-(mpz_class(1)<<(2*(30-mode))));
            if(1024*total>501*(mpz_class(1)<<253)) throw std::runtime_error("Complex angle bound of the transform exceeds 501/1024");
            return bytes;
        }();
        int offset=0;
        for(int mode=0;mode<bands;++mode) {
            Modes coefficients{};
            Box suffix;
            for(int harmonic=mode;harmonic>=0;--harmonic) {
                suffix=2*binom[mode+harmonic+1]*binom[mode-harmonic]-suffix;
                coefficients[harmonic]=(harmonic?2:1)*suffix;
            }
            for(int row=std::min(3*mode,14);row<rows;++row) {
                const auto* entry=reinterpret_cast<const unsigned char*>(bytes.data())+36*(31*offset+parameter_mode);
                ++offset;
                mpz_class center,error;
                mpz_import(center.get_mpz_t(),32,-1,1,0,0,entry);
                if(entry[31]&128) center-=mpz_class(1)<<256;
                mpz_import(error.get_mpz_t(),4,-1,1,0,0,entry+32);
                if(::Box::bits>192) throw std::runtime_error("Unsupported scale");
                const unsigned shift=192-::Box::bits;
                const Box control(::Box((center-error)>>shift,-((-center-error)>>shift)));
                for(int harmonic=0;harmonic<=mode;++harmonic)
                    net[0][row][harmonic]=net[0][row][harmonic]+control*coefficients[harmonic];
            }
        }
        if(offset!=49096) throw std::runtime_error("Control count");
        grid.assign(degree,0);
        for(int index=0;index<=pieces;++index) grid.push_back((1-cosine_knot(index,pieces))/::Box(2));
        grid.insert(grid.end(),degree,::Box(1));
        for(int deriv=1;deriv<=derivatives;++deriv) {
            net[deriv].resize(rows-deriv);
            for(int row=0;row<rows-deriv;++row) {
                const Box factor(::Box(degree+1-deriv)/(::Box(deriv)*(grid[row+degree+1]-grid[row+deriv])));
                for(int mode=0;mode<bands;++mode)
                    net[deriv][row][mode]=factor*(net[deriv-1][row+1][mode]-net[deriv-1][row][mode]);
            }
        }
        for(int mode=0;mode<bands;++mode) {
            endpoint[mode][0]=1;
            for(int term=1;term<=std::min(mode,derivatives+extra);++term)
                endpoint[mode][term]=endpoint[mode][term-1]*(2*(mode*mode-(term-1)*(term-1)))/(term*(2*term-1));
        }
    }

    static std::unique_ptr<FullField> family(int deriv) {
        std::string path="inputs/ordinate-00.profile";
        auto result=std::make_unique<FullField>(deriv,path,0);
        const Box argument=2*Box(slab)-1;
        std::array<Box,31> weights;
        weights[0]=1; weights[1]=argument;
        for(int idx=2;idx<=30;++idx) weights[idx]=intersect(2*argument*weights[idx-1]-weights[idx-2],Box(-1,1));
        constexpr int cutoff=4;
        for(int idx=1;idx<=cutoff;++idx) {
            result->modes.push_back(std::make_unique<FullField>(deriv,path,idx));
            result->weights.push_back(weights[idx]);
        }
        auto real=std::make_unique<FullField>(deriv,path,cutoff+1);
        auto complex=std::make_unique<FullField>(deriv,path,cutoff+1);
        for(int idx=cutoff+1;idx<=30;++idx) {
            FullField field(deriv,path,idx);
            for(int level=0;level<=deriv;++level) for(size_t row=0;row<field.net[level].size();++row) for(int band=0;band<bands;++band) {
                auto ctrl=field.net[level][row][band];
                auto& re=real->net[level][row][band];
                auto& im=complex->net[level][row][band];
                if(idx==cutoff+1) { re=0; im=0; }
                re=re+weights[idx]*ctrl;
                im=im+Box(-1,1)*Box(std::ldexp(1.,2*idx))*ctrl;
            }
        }
        result->modes.push_back(std::move(real));
        result->weights.push_back(1);
        result->modes.push_back(std::move(complex));
        return result;
    }

    Series single(::Box radius,::Box invariant) {
        const auto& rows=radial(radius);
        const auto& cols=angular(invariant);
        Series result;
        for(int radial_order=0;radial_order<=derivatives;++radial_order)
            for(int angular_order=0;angular_order+radial_order<=derivatives;++angular_order) {
                Box value;
                for(int mode=angular_order;mode<bands;++mode) value=value+rows[radial_order][mode]*cols[angular_order][mode];
                result.term[radial_order][angular_order]=value;
            }
        return result;
    }
    Series field(::Box radius,::Box invariant) {
        auto value=single(radius,invariant);
        ellipse=major(value);
        for(size_t idx=0;idx<modes.size();++idx) {
            const auto term=modes[idx]->single(radius,invariant);
            if(idx+1<modes.size()) value=value+term*Series(weights[idx]);
            if(idx+2!=modes.size()) {
                double factor=idx+1==modes.size()?1:std::ldexp(1.,2*(idx+1));
                ellipse=ellipse+major(term)*Series(Box(factor));
            }
        }
        return value;
    }
};
