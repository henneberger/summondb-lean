"""Seeded TPC-H substitutions for the DuckDB 2.0.1 query catalogue.

Each template draws complete binding vectors without replacement. Bind both
arms to the same SQL. Only the current pass goes to the planner. This local
workload is not an implementation of the official qgen random streams.
"""
from datetime import date, timedelta
from random import Random
import re

REGIONS = {
    'AFRICA': ['ALGERIA', 'ETHIOPIA', 'KENYA', 'MOROCCO', 'MOZAMBIQUE'],
    'AMERICA': ['ARGENTINA', 'BRAZIL', 'CANADA', 'PERU', 'UNITED STATES'],
    'ASIA': ['CHINA', 'INDIA', 'INDONESIA', 'JAPAN', 'VIETNAM'],
    'EUROPE': ['FRANCE', 'GERMANY', 'ROMANIA', 'RUSSIA', 'UNITED KINGDOM'],
    'MIDDLE EAST': ['EGYPT', 'IRAN', 'IRAQ', 'JORDAN', 'SAUDI ARABIA'],
}
NATIONS = sum(REGIONS.values(), [])
COLORS = 'almond aquamarine azure beige black blue brown coral cyan forest green ivory lavender lime magenta navy orange pink plum purple red rose salmon sky tan violet white yellow'.split()
BRANDS = [f'Brand#{a}{b}' for a in range(1,6) for b in range(1,6)]
FINISH = ['STANDARD','SMALL','MEDIUM','LARGE','ECONOMY','PROMO']
SURFACE = ['ANODIZED','BURNISHED','PLATED','POLISHED','BRUSHED']
MATERIAL = ['TIN','NICKEL','BRASS','STEEL','COPPER']


def parameters(query, rng):
    choose = rng.choice
    number = rng.randint
    def window(old, end, length, months, step=1):
        start = number(0,months-1) * step
        def month(i):
            return date(1992+i//12,1+i%12,1).isoformat()
        return {old:month(start), end:month(start+length)}
    def year():
        return window('1994-01-01','1995-01-01',12,5,12)
    def pair(a,b):
        return dict(zip((a,b),rng.sample(NATIONS,2)))
    def product():
        return choose(FINISH)+' '+choose(SURFACE)
    if query == 1:
        return {'1998-09-02':str(date(1998,12,1)-timedelta(days=number(60,120)))}
    if query == 2:
        return {'p_size = 15':f'p_size = {number(1,50)}', '%BRASS':'%'+choose(MATERIAL),
                'EUROPE':choose(list(REGIONS))}
    if query == 3:
        return {'BUILDING':choose('AUTOMOBILE BUILDING FURNITURE HOUSEHOLD MACHINERY'.split()),
                '1995-03-15':str(date(1995,3,number(1,31)))}
    if query == 4:
        return window('1993-07-01','1993-10-01',3,58)
    if query == 5:
        return {**year(),'ASIA':choose(list(REGIONS))}
    if query == 6:
        disc = number(2,9)
        return {**year(),'0.05':f'0.{disc-1:02d}','0.07':f'0.{disc+1:02d}',
                'l_quantity < 24':f'l_quantity < {number(24,25)}'}
    if query == 7:
        return pair('FRANCE','GERMANY')
    if query == 8:
        region = choose(list(REGIONS))
        return {'AMERICA':region,'BRAZIL':choose(REGIONS[region]),
                'ECONOMY ANODIZED STEEL':product()+' '+choose(MATERIAL)}
    if query == 9:
        return {'%green%':'%'+choose(COLORS)+'%'}
    if query == 10:
        return window('1993-10-01','1994-01-01',3,24)
    if query == 11:
        return {'GERMANY':choose(NATIONS)}
    if query == 12:
        modes = rng.sample(['REG AIR','AIR','RAIL','SHIP','TRUCK','MAIL','FOB'],2)
        return {**year(),"'MAIL', 'SHIP'":', '.join(map(repr,sorted(modes)))}
    if query == 13:
        a = choose(['special','pending','unusual','express'])
        b = choose(['requests','accounts','packages','deposits'])
        return {'%special%requests%':f'%{a}%{b}%'}
    if query == 14:
        return window('1995-09-01','1995-10-01',1,60)
    if query == 15:
        return window('1996-01-01','1996-04-01',3,58)
    if query == 16:
        return {'Brand#45':choose(BRANDS),'MEDIUM POLISHED%':product()+'%',
                '49, 14, 23, 45, 19, 3, 36, 9':', '.join(map(str,sorted(rng.sample(range(1,51),8))))}
    if query == 17:
        return {'Brand#23':choose(BRANDS),'MED BOX':choose(['SM','LG','MED','JUMBO','WRAP'])+
                ' '+choose('CASE BOX BAG JAR PKG PACK CAN DRUM'.split())}
    if query == 18:
        return {'> 300':f'> {number(312,315)}'}
    if query == 19:
        params = {}
        for brand,old,lo,hi in [(12,1,1,10),(23,10,10,20),(34,20,20,30)]:
            v = number(lo,hi)
            params[f'Brand#{brand}'] = choose(BRANDS)
            params[f'l_quantity >= {old}'] = f'l_quantity >= {v}'
            params[f'l_quantity <= {old} + 10'] = f'l_quantity <= {v} + 10'
        return params
    if query == 20:
        return {**year(),'forest%':choose(COLORS)+'%','CANADA':choose(NATIONS)}
    if query == 21:
        return {'SAUDI ARABIA':choose(NATIONS)}
    if query == 22:
        return {"'13', '31', '23', '29', '30', '18', '17'":
                ', '.join(repr(str(v)) for v in sorted(rng.sample(range(10,35),7)))}
    raise ValueError(query)


def extended_parameters(q, rng):
    # Broader literal domains for long runs. No change to joins or measures.
    params = parameters(q,rng)
    if q==5:
        offset = rng.randrange(60)
        params.update({'1994-01-01': date(1992+offset//12,1+offset%12,1).isoformat(),
                       '1995-01-01': date(1993+offset//12,1+offset%12,1).isoformat()})
    elif q==9:
        colors = COLORS + 'bisque blanched burlywood chartreuse chiffon chocolate cornsilk dark deep dim dodger firebrick floral gainsboro ghost goldenrod honeydew hot lace lawn lemon light linen midnight mint misty moccasin navajo olive orange orchid pale papaya peach peru pink plum powder purple rosy royal saddle sandy seashell sienna slate snow spring steel thistle tomato turquoise wheat'.split()
        params = {'%green%':'%'+rng.choice(colors)+'%'}
    elif q==10:
        i = rng.randrange(60)
        params = {k:date(1992+j//12,1+j%12,1).isoformat() for k,j in
                  [('1993-10-01',i),('1994-01-01',i+3)]}
    elif q==11:
        params['0.0001000000'] = f'0.000{rng.randint(80,120):03d}0000'
    elif q==13:
        a,b = rng.sample('special pending unusual express requests accounts packages deposits'.split(),2)
        params = {'%special%requests%':f'%{a}%{b}%'}
    elif q==18:
        params = {'> 300':f'> {rng.randint(301,315)}'}
    if q in (18,21):
        params['LIMIT 100'] = f'LIMIT {rng.randint(50,150)}'
    return params


def passes(templates, count, seed):
    if not 1 <= count <= 50 or len(templates) != 22:
        raise ValueError('expected 22 queries and 1–50 passes')
    rng = Random(seed)
    seen = [set() for _ in templates]
    for _ in range(count):
        sqls, bindings = [], []
        for q, template in enumerate(templates,1):
            for _attempt in range(1000):
                params = (extended_parameters(q,rng) if count>8 else
                          {'> 300':f'> {rng.randint(301,315)}'} if q==18 and count>4
                          else parameters(q,rng))
                # Longest first, single substitution pass. Never re-replace a
                # substituted token or the prefix of a longer quantity.
                pattern = '|'.join(map(re.escape,sorted(params,key=len,reverse=True)))
                hits = set()
                def substitute(match):
                    hits.add(match[0])
                    return params[match[0]]
                sql = re.sub(pattern,substitute,template)
                if hits != set(params):
                    raise ValueError((q,'catalogue mismatch',set(params)-hits))
                identity = tuple(sorted(params.values())) if q == 7 else sql
                if sql != template and identity not in seen[q-1]:
                    seen[q-1].add(identity)
                    break
            else:
                raise ValueError(f'Q{q} exhausted substitutions')
            sqls.append(sql)
            bindings.append(params)
        yield sqls,bindings
