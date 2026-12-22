import Formalizations.UniversalNull.PrefixDisjoint

/-! Simultaneous placement at every sufficiently large common depth.
The condition precedes the layout and the targets. The one map at a
given depth works on the entire tuple and fixes all other cylinders. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Placement_d / placement_m () bound in M using K₀ :=
  ⟪∀ w P X T R b D V A S z F G r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → system_sat_l(w,P,X,T,R,b,D,V) →
    regular_sat_l(D,V,A,S,z) → family_sat_l(w,P,X,F) → acts_sat_l(w,P,D,V,A,S,F,G,r) →
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ p ∈ q, ∃ n ∈ w, level_sat_l(w,P,b,p,n) ∧
        ∀ N ∈ w, ∀ C E, finite_sat_l(w,C) → layout_sat_l(P,n,N,C) → targets_sat_l(P,n,C,E) →
          ∃ j ∈ w, ∀ m ∈ w, j ⊆ m →
            ∃ f ∈ F, ∃ h ∈ G, entry_sat_l(f,h,r) ∧
              (∀ U, entry_sat_l(q,U,h) → p ∈ U) ∧
              (∀ c ∈ C, ∀ k i a y, tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
                ∀ u ∈ P, ∀ v ∈ P, replaces_sat_l(w,P,i,a,m,y,u,v) → point_sat_l(f,k,u,k,v)) ∧
              (∀ k ∈ w, ∀ x ∈ P,
                (∀ c ∈ C, ∀ i a y, tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
                  ¬ CantorMass.agree_sat_l(i,a,x) ∧ ¬ CantorMass.agree_sat_l(m,y,x)) →
                point_sat_l(f,k,x,k,x))⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Sends_d / sends_m (w P C E m f) in M using K₀ :=
  ⟪(∀ c ∈ C, ∀ k i a y, tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
      ∀ u ∈ P, ∀ v ∈ P, replaces_sat_l(w,P,i,a,m,y,u,v) → point_sat_l(f,k,u,k,v)) ∧
    (∀ k ∈ w, ∀ x ∈ P,
      (∀ c ∈ C, ∀ i a y, tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
        ¬ CantorMass.agree_sat_l(i,a,x) ∧ ¬ CantorMass.agree_sat_l(m,y,x)) →
      point_sat_l(f,k,x,k,x))⟫

theoremₛ sends (hw : M.IsOmega w) (hN : M.mem N w) (layout : Layout_d M P n N C)
    (read : ∀ c d, ent c d H ↔ Arrow_d M C E m c d ∨ Arrow_d M C E m d c)
    (exchange : ∀ k x l y, Point_d M f k x l y ↔ M.mem k w ∧ M.mem x P ∧
      M.mem l w ∧ M.mem y P ∧ Exchange_d pairs w P H k x l y) : Sends_d pairs w P C E m f := by
  constructor
  · intro c hc k i a y ct cy u hu v hv rep
    obtain_dep ⟨s,sy⟩ := (pairs).total m y
    obtain_dep ⟨d,ds⟩ := (pairs).total k s
    have dt : Tile_d M d k m y := ⟨s,ds,sy⟩
    have hk := (hw.isOrdinal kp).transitive N hN k (source layout hc ct).1
    have cd := (read c d).mpr (.inl ⟨hc,k,i,a,y,ct,cy,dt⟩)
    exact (exchange k u k v).mpr ⟨hk,hu,hk,hv,.inl ⟨c,d,cd,i,a,m,y,ct,dt,rep⟩⟩
  intro k hk x hx off
  refine (exchange k x k x).mpr ⟨hk,hx,hk,hx,.inr ⟨?_,rfl,rfl⟩⟩
  intro c d cd cx
  rcases (read c d).mp cd with ⟨hc,l,i,a,y,ct,cy,_⟩ | ⟨hd,l,i,a,y,dt,dy,ct⟩
  · obtain ⟨rfl,ax⟩ := footprint ct cx
    exact (off c hc i a y ct cy).1 ax
  obtain ⟨rfl,yx⟩ := footprint ct cx
  exact (off d hd i a y dt dy).2 yx

theoremₛ placement_in_model : Placement_d pairs := by
  intro w P X T R b D V A S z F G r hw power sys reg fam act q hq ne
  obtain_dep ⟨p,pq,n,hn,level,law⟩ := stabilizer_in_model Z w P X T R b D V A S z F G r
    hw power sys reg fam act q hq ne
  refine ⟨p,pq,n,hn,level,?_⟩
  intro N hN C E fin layout target
  obtain_dep ⟨j,hj,nj,dist⟩ := target_depth Z hw power hN fin target
  refine ⟨j,hj,?_⟩
  intro m hm jm
  obtain_dep ⟨B,suc,hB⟩ := hw.1.2 m hm
  obtain_dep ⟨H,read⟩ := arrows Z hw hN hm layout target
  obtain ⟨mat,inside⟩ := disjoint Z hw hm (fun i hi => jm i (nj i hi))
    layout target (dist m jm) read suc
  obtain_dep ⟨f,hf,h,hh,fh,_,exchange,fixed⟩ := law B hB H mat inside
  exact ⟨f,hf,h,hh,fh,fixed,sends Z hw hN layout read exchange⟩

def placement : Sentence := ⟨placement_m,placement_m_freeClosed⟩

theoremₛ derives_placement : Derives ZFC placement := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (placement_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (placement_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
