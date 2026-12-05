#pragma once
#include "binary.hpp"
#include <vector>

#include "record.hpp"
class Band {
    int size, width;
    std::vector<double> entries;
    double& at(int row,int column) {
        if (column<row) std::swap(row,column);
        if (column-row>width) throw std::logic_error("band overflow");
        return entries[std::size_t(row)*(width+1)+column-row];
    }
public:
    Band(int count,int radius):size(count),width(radius),entries(std::size_t(count)*(radius+1)) {}
    void add(int row,int column,Binary value) {
        if (row<0 || column<0) return;
        auto& target=at(row,column);
        const auto enclosed=Binary(target)+value;
        if (!std::isfinite(enclosed.lo) || !std::isfinite(enclosed.hi)) throw Unresolved{};
        target=enclosed.lo;
        if(row!=column) {
            const auto delta=add_down(enclosed.lo,-enclosed.hi);
            at(row,row)=add_down(at(row,row),delta);
            at(column,column)=add_down(at(column,column),delta);
        }
    }
    int inertia() {
        int negative=0;
        for(int row=0;row<size;++row) {
            const double pivot=at(row,row);
            if(pivot==0 || !std::isfinite(pivot)) throw Unresolved{};
            case_record::number(pivot);
            negative+=pivot<0;
            const int end=std::min(size,row+width+1);
            for(int col=row+1;col<end;++col) {
                if(at(row,col)==0) continue;
                Binary multiplier=Binary(at(row,col))/std::abs(pivot);
                if(pivot>0) multiplier=-multiplier;
                for(int other=col;other<end;++other) if(at(row,other)!=0)
                    add(col,other,multiplier*at(row,other));
            }
        }
        return negative;
    }
};
