// track cert table.txt v0 v1 ...   (vi = "-" or comma list of 28 digits for relator i)
// For every lemma l = r computes nu with  l = phi(nu) r, where phi(nu) = prod t_i^nu_i,
// t_i = r_i^-1 t r_i.  Prints nu of the last lemma.
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <array>
using namespace std;
typedef array<uint8_t,28> V;
int nxt[28][4];
int main(int argc,char**argv){
  FILE*f=fopen(argv[2],"r"); char rep[256]; int i;
  while(fscanf(f,"%d %s",&i,rep)==2) for(int c=0;c<4;c++) fscanf(f,"%d",&nxt[i][c]);
  fclose(f);
  f=fopen(argv[1],"r"); int k; fscanf(f,"rels %d",&k);
  vector<V> nu; vector<string> L,R; static char buf[1<<20], b2[1<<20];
  for(int j=0;j<k;j++){ fscanf(f,"%s",buf); L.push_back(buf); R.push_back(""); V v{}; 
    const char*a=argv[3+j]; if(strcmp(a,"-")) for(int q=0;q<28;q++) v[q]=a[q]-'0'; nu.push_back(v);}
  size_t n; 
  while(fscanf(f," L %s %s %zu",buf,b2,&n)==3){
    string w=buf, r=b2; if(w=="-")w=""; if(r=="-")r="";
    string l=w; V acc{};
    for(size_t s=0;s<n;s++){
      char tok[64]; fscanf(f,"%s",tok);
      int x,y,p;
      if(tok[0]=='d'||tok[0]=='i'){ sscanf(tok+2,"%d:%d",&y,&p); char c="aAbB"[y], ci="aAbB"[y^1];
        if(tok[0]=='d'){ if(w[p]!=c||w[p+1]!=ci){fprintf(stderr,"bad del\n");return 1;} w.erase(p,2);} else { w.insert(p,string(1,c)+ci);} continue; }
      sscanf(tok,"%d:%d:%d",&x,&y,&p);
      const string &from=y?R[x]:L[x], &to=y?L[x]:R[x];
      if(w.compare(p,from.size(),from)){fprintf(stderr,"bad rw\n");return 1;}
      // move nu[x] by the prefix: i -> trace of prefix^-1 from i
      int perm[28]; for(int q=0;q<28;q++){ int c=q; for(int z=p-1;z>=0;z--){ int lt=strchr("aAbB",w[z])-"aAbB"; c=nxt[c][lt^1]; } perm[q]=c; }
      for(int q=0;q<28;q++) if(nu[x][q]) acc[perm[q]]=(acc[perm[q]]+(y?3-nu[x][q]:nu[x][q]))%3;
      w.replace(p,from.size(),to);
    }
    if(w!=r){fprintf(stderr,"chain mismatch\n");return 1;}
    L.push_back(l); R.push_back(r); nu.push_back(acc);
  }
  for(int q=0;q<28;q++) putchar('0'+nu.back()[q]); putchar('\n');
  size_t nz=0; for(auto&v:nu){ bool z=false; for(auto x:v) if(x) z=true; nz+=z;} fprintf(stderr,"%zu lemmas, %zu with nonzero vector\n",nu.size()-k,nz);
}
