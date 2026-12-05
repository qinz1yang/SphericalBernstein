class FullField {
    static constexpr int bands=96, pieces=512, degree=13, rows=pieces+degree;
    using Modes=std::array<Box,bands>;
    using Jets=std::array<Modes,input_order+1>;
    int derivatives;
    ::Box tau;
    std::vector<::Box> grid;
    std::array<std::vector<Modes>,input_order+1> net;
    std::unique_ptr<FullField> linear_field;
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
    explicit FullField(int deriv,const std::string& path):derivatives(deriv) {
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
        for(int mode=0;mode<bands;++mode) {
            Modes coefficients{};
            Box suffix;
            for(int harmonic=mode;harmonic>=0;--harmonic) {
                suffix=2*binom[mode+harmonic+1]*binom[mode-harmonic]-suffix;
                coefficients[harmonic]=(harmonic?2:1)*suffix;
            }
            for(int row=std::min(3*mode,14);row<rows;++row) {
                const Box control(read_wide(input));
                for(int harmonic=0;harmonic<=mode;++harmonic)
                    net[0][row][harmonic]=net[0][row][harmonic]+control*coefficients[harmonic];
            }
        }
        if(input>>tag) throw std::runtime_error("Surplus full field controls");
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

    static std::unique_ptr<FullField> family(int deriv,const std::string& manifest) {
        std::ifstream input(manifest);
        std::string tag,name;
        if(!(input>>tag) || tag!="CARTAN_PARAMETER_NODAL_V1") throw std::runtime_error("Nodal family header");
        std::vector<::Box> sites;
        std::vector<std::string> paths;
        while(input>>std::ws && input.peek()!=std::char_traits<char>::eof()) {
            const auto site=read_wide(input);
            if(!(input>>name) || site.lo!=site.hi || (!sites.empty() && site.lo<=sites.back().hi)) throw std::runtime_error("Invalid family node");
            paths.push_back(name);
            sites.push_back(site);
        }
        if(sites.size()!=31 || sites.front().lo!=0 || sites.back().hi!=::Box(1).hi) throw std::runtime_error("Degree thirty sites");
        size_t nearest=0;
        for(size_t node=1;node<sites.size();++node)
            if((sites[node]-reference_d).abs_upper()<(sites[nearest]-reference_d).abs_upper()) nearest=node;
        auto result=std::make_unique<FullField>(deriv,paths[nearest]);
        auto original=result->net;
        using Net=decltype(original);
        std::array<Net,10> slope;
        for(auto& coefficient:slope) for(int level=0;level<=deriv;++level) coefficient[level].resize(rows-level);
        const ::Box half=::Box(slab.hi-reference_d.lo,slab.hi-reference_d.lo);
        for(size_t node=0;node<sites.size();++node) {
            if(node==nearest) continue;
            std::array<::Box,31> cardinal{};
            cardinal[0]=1;
            int degree_used=0;
            for(size_t other=0;other<sites.size();++other) if(other!=node) {
                const auto denominator=sites[node]-sites[other];
                const auto constant=(reference_d-sites[other])/denominator,linear=half/denominator;
                for(int term=++degree_used;term>0;--term) cardinal[term]=constant*cardinal[term]+linear*cardinal[term-1];
                cardinal[0]=constant*cardinal[0];
            }
            mpz_class tail=0;
            for(int term=11;term<=30;++term) tail+=cardinal[term].abs_upper();
            const Box constant(cardinal[0]+::Box(-tail,tail));
            std::array<Box,10> higher; for(int term=0;term<10;++term) higher[term]=Box(cardinal[term+1]);
            const FullField next(deriv,paths[node]);
            if(next.tau.lo!=next.tau.hi || next.tau.lo!=result->tau.lo || result->tau.lo!=result->tau.hi) throw std::runtime_error("Variable radial stretch");
            for(int level=0;level<=deriv;++level) for(size_t row=0;row<original[level].size();++row) for(int mode=0;mode<bands;++mode) {
                const auto anchor=original[level][row][mode];
                const auto difference=next.net[level][row][mode]-anchor;
                result->net[level][row][mode]=result->net[level][row][mode]+constant*difference;
                for(int term=0;term<10;++term) slope[term][level][row][mode]=slope[term][level][row][mode]+higher[term]*difference;
            }
        }
        if(std::getenv("KEEP_LINEAR")) {
            result->linear_field=std::make_unique<FullField>(deriv,paths[nearest]);
            result->linear_field->net=std::move(slope[0]);
        }
        for(int level=0;level<=deriv;++level) for(size_t row=0;row<original[level].size();++row) for(int mode=0;mode<bands;++mode) {
            auto& enclosure=result->net[level][row][mode];
            if(!result->linear_field) enclosure=enclosure+Box(-1,1)*slope[0][level][row][mode];
            for(int term=1;term<10;++term) enclosure=enclosure+Box(term%2?0:-1,1)*slope[term][level][row][mode];
        }
        return result;
    }

    Series field(::Box radius,::Box invariant) {
        const auto& rows=radial(radius);
        const auto& cols=angular(invariant);
        Series result;
        for(int radial_order=0;radial_order<=derivatives;++radial_order)
            for(int angular_order=0;angular_order+radial_order<=derivatives;++angular_order) {
                Box value;
                for(int mode=angular_order;mode<bands;++mode) value=value+rows[radial_order][mode]*cols[angular_order][mode];
                result.term[radial_order][angular_order]=value;
            }
        if(linear_field) {
            const auto linear=linear_field->field(radius,invariant);
            for(int dr=0;dr<=derivatives;++dr) for(int dc=0;dc<=derivatives-dr;++dc)
                result.term[dr][dc]=result.term[dr][dc]+Box(-1,1)*linear.term[dr][dc];
        }
        return result;
    }
};
