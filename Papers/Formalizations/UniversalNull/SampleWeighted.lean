import Formalizations.UniversalNull.SampleSelector

/-! Uniform lower bounds for a mixture on every finite set of
formats. The bound for an event depends on one witnessing format
and the fixed selector, never on the other formats present. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate BoundAt_d / boundAt_m (w B E F i x k) in M using K₀ :=
  ⟪∃ D, entry_sat_l(i,D,B) ∧ ∃ n ∈ w, entry_sat_l(x,n,D) ∧
    ∃ m ∈ w, frequent_sat_l(E,F,m,i) ∧ ∃ W, Formula.satisfies_isCartesianProduct_iff(W,m,n) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(W,k)⟫

theoremₛ assign_bound (hw : M.IsOmega w) (sch : Schedule_d pairs w A R z B)
    (freq : ∀ i, M.mem i w → ∃ n, M.mem n w ∧ Frequent_d pairs E F n i)
    (hx : M.mem x A) (ne : x ≠ z) :
    ∃ i, M.mem i w ∧ ∃ k, M.mem k w ∧ BoundAt_d pairs w B E F i x k := by
  obtain_dep ⟨i,hi,D,id',n,hn,xn⟩ := sch.2 x hx ne
  obtain_dep ⟨m,hm,fr⟩ := freq i hi
  obtainₛ W,mn := ⟪m × n⟫ using pairs
  obtain_dep ⟨k,hk,size⟩ := ZF.finite_product_l pairs zf hw
    ⟨m,hm,CantorMass.refl Z m⟩ ⟨n,hn,CantorMass.refl Z n⟩ mn
  exact ⟨i,hi,k,hk,D,id',n,hn,xn,m,hm,fr,W,mn,size⟩

theoremₛ weighted (hw : M.IsOmega w) (sch : Schedule_d pairs w A R z B)
    (tr : Trials_d pairs w C H E) (sel : Selects_d M w C F)
    (fin : Finite_d pairs w K) (sub : M.MemberSubset K w) (inh : ∃ i, M.mem i K) :
    ∃ N P O G, Trials_d pairs w N P O ∧ Panel_d pairs A R z N G ∧
      ∀ i, M.mem i K → ∀ x k, BoundAt_d pairs w B E F i x k → Frequent_d pairs O G k x := by
  obtain_dep ⟨J,I,L,g,tr',panels⟩ := sync_rates Z hw sch fin sub
  obtainₛ N,cj := ⟪C × J⟫ using pairs
  obtain_dep ⟨P,O,all,blocks,wide⟩ := product_trials Z hw tr tr' cj
  obtain_dep ⟨G,pg,send⟩ := route_panel Z hw sub inh (A := A) (R := R) (z := z)
    (g := g) (fun i h => by
      obtain_dep ⟨U,iu,uniq,panel,_⟩ := panels i h
      exact ⟨U,iu,uniq,panel⟩) cj
  refine ⟨N,P,O,G,all,pg,?_⟩
  rintro i hi x k ⟨D,id',n,_,xn,m,_,fr,W,mn,size⟩
  obtain_dep ⟨U,iu,_,_,freq⟩ := panels i hi
  apply rectangle_frequency Z mn size fr (freq D id' x n xn) tr tr' blocks wide
  intro j hj yes a ha hit c key
  obtain ⟨ij,no⟩ := (sel j hj i (sub i hi)).mp yes
  exact send i hi U iu x j a c ((cj c).mpr ⟨j,hj,a,ha,key⟩) key ij no hit


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
