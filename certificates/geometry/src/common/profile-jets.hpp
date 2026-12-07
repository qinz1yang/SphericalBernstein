#pragma once

class ProfileJets {
    int rows, columns;
    std::vector<Series> cells;

    static int cell(const mpz_class& endpoint, int count) {
        const mpz_class index=(endpoint*count)>>::Box::bits;
        return std::clamp(int(index.get_si()),0,count-1);
    }

public:
    explicit ProfileJets(const char* path) {
        std::ifstream file(path);
        std::string magic,low_word,high_word,rows_word,columns_word;
        if(!(file>>magic>>low_word>>high_word>>rows_word>>columns_word) || magic!="SPECTRAL30_JETS1")
            throw std::runtime_error("Invalid spectral jet header");
        mpq_class low=::decimal_rational(low_word), high=::decimal_rational(high_word);
        rows=::decimal_int(rows_word,1,4000000); columns=::decimal_int(columns_word,1,4000000);
        if(low>high ||
           ::Box::rational(low).lo>slab.lo || ::Box::rational(high).hi<slab.hi || rows<1 || columns<1 ||
           static_cast<long>(rows)*columns>4000000) throw std::runtime_error("Invalid spectral jet header");
        if(low*mpq_class(mpz_class(1)<<::Box::bits)>slab.lo || high*mpq_class(mpz_class(1)<<::Box::bits)<slab.hi)
            throw std::runtime_error("Requested slab escapes spectral input");
        cells.resize(static_cast<size_t>(rows)*columns);
        for(auto& jet:cells) for(int radial=0;radial<=5;++radial) for(int angular=0;angular<=5-radial;++angular) {
            if(!(file>>low_word>>high_word)) throw std::runtime_error("Invalid spectral jet enclosure");
            low=::decimal_rational(low_word); high=::decimal_rational(high_word);
            if(low>high) throw std::runtime_error("Invalid spectral jet enclosure");
            jet.term[radial][angular]=Box(energy_interval::hull(::Box::rational(low),::Box::rational(high)));
        }
        if(file>>magic) throw std::runtime_error("Trailing spectral jets");
    }

    Series value(::Box radial, ::Box angular, int degree) const {
        const int first_row=cell(radial.lo,rows), last_row=cell(radial.hi,rows);
        const int first_col=cell(angular.lo,columns), last_col=cell(angular.hi,columns);
        Series result=cells[first_row*columns+first_col];
        for(int row=first_row;row<=last_row;++row) for(int col=first_col;col<=last_col;++col) {
            const auto& jet=cells[row*columns+col];
            for(int dr=0;dr<=degree;++dr) for(int dc=0;dc<=degree-dr;++dc) {
                auto& interval=result.term[dr][dc];
                interval.lo=std::min(interval.lo,jet.term[dr][dc].lo);
                interval.hi=std::max(interval.hi,jet.term[dr][dc].hi);
            }
        }
        return result;
    }
};
