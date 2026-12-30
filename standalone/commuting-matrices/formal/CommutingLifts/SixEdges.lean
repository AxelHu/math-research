module
public import CommutingLifts.Rule
public import CommutingLifts.Pairing

/-!
# The six-edge certificate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Certificate

open Sign Shape Edge Move

/-- The 51 rules. The suffix uses x,y,z in place of A,B,C. -/
def rules : List Rule :=
  [⟨true,c,x,b,c,T,eq,gt⟩, ⟨true,c,x,b,c,T,gt,lt⟩, ⟨true,c,x,b,c,H,gt,gt⟩,
   ⟨true,c,a,y,c,T,eq,gt⟩, ⟨true,c,a,y,c,T,gt,lt⟩, ⟨true,c,a,y,c,H,gt,gt⟩,
   ⟨false,z,x,b,c,T,lt,eq⟩, ⟨false,z,x,b,c,T,lt,gt⟩, ⟨false,z,x,b,c,T,eq,eq⟩,
   ⟨false,z,x,b,c,T,eq,gt⟩, ⟨false,z,x,b,c,T,gt,lt⟩, ⟨false,z,x,b,c,H,gt,lt⟩,
   ⟨false,z,x,b,c,H,gt,eq⟩, ⟨false,z,x,b,c,H,gt,gt⟩, ⟨false,z,a,y,c,T,lt,eq⟩,
   ⟨false,z,a,y,c,T,lt,gt⟩, ⟨false,z,a,y,c,T,eq,eq⟩, ⟨false,z,a,y,c,T,eq,gt⟩,
   ⟨false,z,a,y,c,T,gt,lt⟩, ⟨false,z,a,y,c,H,gt,lt⟩, ⟨false,z,a,y,c,H,gt,eq⟩,
   ⟨false,z,a,y,c,H,gt,gt⟩, ⟨false,z,a,b,z,T,gt,lt⟩, ⟨false,z,a,b,z,T,gt,eq⟩,
   ⟨false,z,a,b,z,H,gt,lt⟩, ⟨false,c,x,b,z,T,eq,gt⟩, ⟨false,c,x,b,z,H,lt,gt⟩,
   ⟨false,c,x,b,z,H,gt,gt⟩, ⟨false,c,a,y,z,T,eq,gt⟩, ⟨false,c,a,y,z,H,lt,gt⟩,
   ⟨false,c,a,y,z,H,gt,gt⟩, ⟨true,z,b,a,c,T,lt,eq⟩, ⟨true,z,b,a,c,T,eq,lt⟩,
   ⟨true,z,b,a,c,T,eq,eq⟩, ⟨true,z,b,a,c,H,lt,lt⟩, ⟨true,z,b,a,c,H,gt,lt⟩,
   ⟨true,z,b,a,c,H,gt,eq⟩, ⟨true,c,y,a,c,T,lt,gt⟩, ⟨true,c,y,a,c,T,eq,lt⟩,
   ⟨true,c,y,a,c,H,lt,lt⟩, ⟨true,c,b,x,c,T,lt,gt⟩, ⟨true,c,b,x,c,T,eq,lt⟩,
   ⟨true,c,b,x,c,H,lt,lt⟩, ⟨true,c,b,a,z,T,lt,gt⟩, ⟨true,c,b,a,z,T,eq,lt⟩,
   ⟨true,c,b,a,z,T,gt,lt⟩, ⟨true,c,b,a,z,H,lt,lt⟩, ⟨true,c,b,a,z,H,lt,gt⟩,
   ⟨false,z,b,a,z,T,lt,eq⟩, ⟨false,z,b,a,z,T,lt,gt⟩, ⟨false,z,b,a,z,H,lt,gt⟩]

def boundary : List Tile :=
  [⟨T,a,b,z,a,b,z,eq,lt,eq⟩, ⟨T,b,a,z,b,a,z,eq,lt,eq⟩]

/-- A witness with 223 pairs. The order of the moves is left to right. -/
def matching : Script :=
  [(144,[cyc,rot,rot]), (82,[cyc,cyc,rot,exch]), (69,[cyc,cyc,rot,exch]),
   (307,[exch]), (305,[exch]), (303,[exch]),
   (42,[cyc,rot,rot]), (429,[cyc,cyc,rot,exch]), (163,[cyc,cyc,rot]),
   (332,[exch]), (330,[exch]), (328,[exch]),
   (82,[cyc,cyc,rot,exch]), (104,[cyc,rot,rot]), (108,[cyc,rot,rot]),
   (278,[exch]), (276,[exch]), (274,[exch]),
   (144,[cyc,cyc,rot,exch]), (11,[rot,cut,rot,rot]), (26,[cyc,rot,rot,exch]),
   (299,[exch]), (297,[exch]), (295,[exch]),
   (162,[cyc,cyc,rot,rot,rot,rot]), (149,[cyc,cyc,rot,cut,exch]), (153,[cyc,cyc,rot,rot,rot,rot]),
   (278,[rot,rot,rot]), (276,[rot,rot,rot]), (274,[rot,rot,rot]),
   (26,[cyc,rot,rot]), (138,[cyc,cyc,rot]), (298,[rot,rot,rot]),
   (296,[rot,rot,rot]), (294,[rot,rot,rot]), (123,[cyc,rot,rot]),
   (126,[cyc,rot,rot]), (129,[cyc,cut,rot,rot]), (247,[exch]),
   (245,[exch]), (243,[exch]), (27,[cyc,cyc,rot]),
   (36,[cyc,cyc,rot]), (95,[cyc,cut,rot,rot]), (262,[exch]),
   (260,[exch]), (258,[exch]), (107,[cyc,rot,rot,exch]),
   (224,[exch]), (222,[exch]), (220,[exch]),
   (20,[cyc,cyc,rot]), (28,[cyc,cyc,rot]), (77,[cyc,rot,rot,exch]),
   (236,[exch]), (234,[exch]), (232,[exch]),
   (97,[cyc,rot,cut,rot]), (99,[cyc,rot,rot]), (220,[rot,rot,rot]),
   (218,[rot,rot,rot]), (216,[rot,rot,rot]), (83,[cyc,rot,rot]),
   (76,[cyc,rot,rot]), (70,[cyc,rot,rot]), (229,[rot,rot,rot]),
   (227,[rot,rot,rot]), (225,[rot,rot,rot]), (57,[cyc,cyc,rot,exch]),
   (188,[rot,rot,exch,cut,rot]), (186,[rot,rot,exch,cut,rot]), (184,[rot,rot,exch,cut,rot]),
   (52,[cyc,cyc,rot,exch]), (40,[cyc,cyc,rot,exch]), (250,[exch]),
   (248,[exch]), (246,[exch]), (41,[cyc,cyc,rot,exch]),
   (140,[rot,rot,exch,par,rot]), (138,[rot,rot,exch,par,rot]), (136,[rot,rot,exch,par,rot]),
   (36,[cyc,cyc,rot,exch]), (26,[cyc,cyc,rot,exch]), (223,[exch]),
   (221,[exch]), (219,[exch]), (38,[cyc,cyc,rot,exch]),
   (73,[rot,cut,rot,rot]), (204,[exch]), (202,[exch]),
   (200,[exch]), (87,[cyc,cyc,rot,rot,rot,rot]), (74,[cyc,cyc,rot,cut,exch]),
   (78,[cyc,cyc,rot,rot,rot,rot]), (234,[rot,rot,rot]), (232,[rot,rot,rot]),
   (230,[rot,rot,rot]), (78,[cyc,cyc,rot,rot,rot,rot]), (67,[cyc,cyc,rot,cut,exch]),
   (70,[cyc,cyc,rot,rot,rot,rot]), (84,[rot,rot,cut,rot]), (82,[rot,rot,cut,rot]),
   (80,[rot,rot,cut,rot]), (69,[cyc,cyc,rot,rot,rot,rot]), (60,[cyc,cyc,rot,cut,exch]),
   (62,[cyc,cyc,rot,rot,rot,rot]), (201,[rot,rot,rot]), (199,[rot,rot,rot]),
   (197,[rot,rot,rot]), (22,[rot,exch,cut,rot,rot]), (118,[rot,rot,exch,cut,rot]),
   (116,[rot,rot,exch,cut,rot]), (114,[rot,rot,exch,cut,rot]), (22,[rot,exch,cut,rot,rot]),
   (173,[exch]), (171,[exch]), (169,[exch]),
   (31,[cyc,rot,rot,par]), (75,[rot,rot,exch,par,rot]), (73,[rot,rot,exch,par,rot]),
   (71,[rot,rot,exch,par,rot]), (31,[cyc,exch,cut,rot,rot]), (151,[exch]),
   (149,[exch]), (147,[exch]), (139,[exch]),
   (137,[exch]), (135,[exch]), (28,[cyc,rot,rot,rot,rot,rot]),
   (161,[rot,rot,rot]), (159,[rot,rot,rot]), (157,[rot,rot,rot]),
   (16,[cyc,rot,rot,cut,exch]), (36,[rot,rot,cut,rot]), (34,[rot,rot,cut,rot]),
   (32,[rot,rot,cut,rot]), (15,[cyc,rot,rot,rot,rot,rot]), (139,[rot,rot,rot]),
   (137,[rot,rot,rot]), (135,[rot,rot,rot]), (154,[exch]),
   (152,[exch]), (150,[exch]), (145,[exch]),
   (143,[exch]), (141,[exch]), (148,[rot,rot,rot]),
   (146,[rot,rot,rot]), (144,[rot,rot,rot]), (31,[exch]),
   (29,[exch]), (27,[exch]), (55,[rot,rot,rot]),
   (53,[rot,rot,rot]), (51,[rot,rot,rot]), (40,[rot,rot,rot]),
   (38,[rot,rot,rot]), (36,[rot,rot,rot]), (16,[exch]),
   (14,[exch]), (12,[exch]), (34,[rot,rot,rot]),
   (32,[rot,rot,rot]), (30,[rot,rot,rot]), (22,[rot,rot,rot]),
   (20,[rot,rot,rot]), (18,[rot,rot,rot]), (27,[cyc,rot,rot,exch,cut,rot,rot]),
   (8,[cyc,rot]), (18,[cyc,rot,rot,exch,cut,rot,rot]), (2,[cyc,cyc,rot,rot]),
   (37,[cyc,rot,par]), (41,[cyc,rot,rot,exch,cut,rot,rot]), (6,[cyc,rot]),
   (52,[cyc,cyc,cut,rot,rot]), (80,[cyc,cyc,cut,rot,rot]), (73,[cyc,cyc,cut,rot,rot]),
   (18,[cyc,rot,rot,exch,cut,rot,rot]), (1,[cyc,rot]), (39,[cyc,cyc,rot,rot,exch,par]),
   (54,[cyc,cyc,rot,rot,exch,par]), (70,[cyc,rot]), (46,[rot,cut,rot,rot,exch]),
   (40,[cyc,cyc,rot,rot]), (64,[cyc,cyc,rot,rot]), (58,[cyc,cyc,rot,rot]),
   (57,[cyc,rot]), (46,[cyc,rot,cut]), (34,[cyc,cyc,rot,rot]),
   (54,[cyc,cyc,rot,rot]), (50,[cyc,cyc,rot,rot]), (49,[cyc,rot]),
   (40,[cyc,rot,cut]), (24,[cyc,cyc,rot,rot,cut]), (18,[cyc,rot,rot,cut,rot,rot,exch]),
   (33,[cyc,cyc,rot,rot,cut]), (19,[cyc,cyc,rot,rot,exch]), (10,[rot,cut,rot,rot]),
   (42,[cyc,rot,exch]), (26,[cyc,cyc,rot,rot,exch]), (25,[cyc,rot]),
   (27,[cyc,rot]), (32,[cyc,rot]), (38,[cyc,rot]),
   (31,[cyc,rot,exch]), (27,[cyc,cyc,cut,rot,rot]), (23,[cyc,cyc,rot,rot,exch]),
   (28,[cyc,rot]), (12,[cyc,cyc,rot,rot]), (21,[cyc,cyc,rot,rot]),
   (19,[cyc,cyc,rot,rot]), (16,[cyc,cyc,rot,rot]), (8,[cyc,rot,exch]),
   (16,[cyc,cyc,rot,rot,exch]), (5,[rot,cut,rot,rot]), (6,[cyc,cyc,rot,rot]),
   (11,[cyc,cyc,cut,rot,rot]), (8,[cyc,cyc,rot,rot]), (7,[cyc,cyc,rot,rot]),
   (6,[cyc,cyc,rot,rot]), (0,[cyc,rot,exch]), (1,[cyc,cyc,rot,rot,exch]),
   (0,[cyc,rot,exch])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem checked : check matching (rules.flatMap Rule.expand ++ boundary) = true := by
  decide +kernel

theorem boundary_zero [CharP K 2] (M : Labeling I K) (h : Compatible M) :
    (boundary.map (Tile.orbit M)).sum = 0 := by
  have he := sound M _ _ checked
  rwa [List.map_append,List.sum_append,Rule.total_zero _ _ h,zero_add] at he

end Certificate

end
end CommutingLifts
