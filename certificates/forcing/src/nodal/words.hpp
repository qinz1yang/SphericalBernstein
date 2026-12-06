#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// Profiles, node lines and partition cells are read as whole ASCII words in base 10, with a fixed number of
// words on each line.
inline bool digits(const std::string& text){
    return !text.empty() && std::all_of(text.begin(),text.end(),[](unsigned char c){return c>='0' && c<='9';});
}

inline long whole(const std::string& text,long low,long high){
    if(!digits(text)) throw std::runtime_error("Expected a decimal integer");
    const auto first=text.find_first_not_of('0');
    const std::string significant=first==std::string::npos?"0":text.substr(first);
    if(significant.size()>18) throw std::runtime_error("Integer out of range");
    long value=std::stol(significant);
    if(value<low || value>high) throw std::runtime_error("Integer out of range");
    return value;
}

inline mpq_class fraction(const std::string& text){
    auto slash=text.find('/');
    std::string top=text.substr(0,slash), bottom=slash==std::string::npos?"1":text.substr(slash+1);
    if(!digits(top) || !digits(bottom) || bottom.find_first_not_of('0')==std::string::npos) throw std::runtime_error("Expected a decimal rational");
    mpq_class value(top+"/"+bottom,10);
    value.canonicalize();
    return value;
}

inline std::vector<std::string> words(const std::string& line){
    std::istringstream stream(line);
    std::vector<std::string> result;
    for(std::string word;stream>>word;) result.push_back(word);
    return result;
}

inline mpq_class signed_fraction(const std::string& text){
    const bool negative=!text.empty() && text[0]=='-';
    const mpq_class value=fraction(negative?text.substr(1):text);
    return negative?mpq_class(-value):value;
}

inline long signed_whole(const std::string& text,long low,long high){
    const bool negative=!text.empty() && text[0]=='-';
    const long magnitude=whole(negative?text.substr(1):text,0,999999999999999999L);
    const long value=negative?-magnitude:magnitude;
    if(value<low || value>high) throw std::runtime_error("Integer out of range");
    return value;
}
