import Formalizations.UniversalNull.PrefixSections

/-! A disjoint matching of source and target cylinders. Its symmetric
extension fixes the complement of their union pointwise. -/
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

section
variable (M : Structure.{u})
set_predicate Covers_d / covers_m (c k x) in M :=
  ⟪∃ i a, tile_sat_l(c,k,i,a) ∧ CantorMass.agree_sat_l(i,a,x)⟫

set_predicate Matching_d / matching_m (P N H) in M :=
  ⟪(∀ c d, entry_sat_l(c,d,H) → entry_sat_l(d,c,H) ∧
      ∃ k ∈ N, ∃ i ∈ N, ∃ a, tile_sat_l(c,k,i,a)) ∧
    ∀ c d e r k, ∀ x ∈ P, entry_sat_l(c,d,H) → entry_sat_l(e,r,H) →
      Covers_d(c,k,x) → Covers_d(e,k,x) →
        Formula.satisfies_extensionalEq_iff_eq(c,e) ∧ Formula.satisfies_extensionalEq_iff_eq(d,r)⟫

set_predicate Idle_d / idle_m (H k x) in M :=
  ⟪∀ c d, entry_sat_l(c,d,H) → ¬ Covers_d(c,k,x)⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Exchange_d / exchange_m (w P H k x l y) in M using K₀ :=
  ⟪(∃ c d, entry_sat_l(c,d,H) ∧ applies_sat_l(w,P,c,d,k,x,l,y)) ∨
    (idle_sat_l(H,k,x) ∧ Formula.satisfies_extensionalEq_iff_eq(k,l) ∧
      Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

set_predicate ExchangePair_d / exchangePair_m (w P H r s) in M using K₀ :=
  ⟪∃ k x l y, kpair_sat_l(r,k,x) ∧ kpair_sat_l(s,l,y) ∧ Exchange_d(w,P,H,k,x,l,y)⟫
end

theoremₛ sizes (match' : Matching_d M P N H) (cd : ent c d H) (ct : Tile_d M c k i a) :
    M.mem k N ∧ M.mem i N := by
  obtain_dep ⟨l,hl,j,hj,b,t⟩ := (match'.1 c d cd).2
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
  exact ⟨hl,hj⟩

theoremₛ exchange_total (hw : M.IsOmega w) (power : pow P w) (hN : M.mem N w)
    (match' : Matching_d M P N H) (hk : M.mem k w) (hx : M.mem x P) :
    ∃ l, M.mem l w ∧ ∃ y, M.mem y P ∧ Exchange_d pairs w P H k x l y := by
  by_cases use : ∃ c d, ent c d H ∧ Covers_d M c k x
  · obtain_dep ⟨c,d,cd,i,a,ct,ax⟩ := use
    obtain_dep ⟨l,hl,j,hj,b,dt⟩ := (match'.1 d c (match'.1 c d cd).1).2
    obtain_dep ⟨t,ht,tx⟩ := strip Z hw power ax
    have le := (hw.isOrdinal kp).transitive.memberSubset hN
    obtain_dep ⟨y,hy,ty⟩ := attach Z hw power (le j hj) b t
    exact ⟨l,le l hl,y,hy,.inl ⟨c,d,cd,i,a,j,b,ct,dt,t,ht,tx,ty⟩⟩
  exact ⟨k,hk,x,hx,.inr ⟨fun c d cd cover => use ⟨c,d,cd,cover⟩,rfl,rfl⟩⟩

theoremₛ exchange_unique (hw : M.IsOmega w) (power : pow P w) (hN : M.mem N w)
    (match' : Matching_d M P N H) (hx : M.mem x P) (hy : M.mem y P) (hv : M.mem v P)
    (first : Exchange_d pairs w P H k x l y) (second : Exchange_d pairs w P H k x m v) :
    l = m ∧ y = v := by
  rcases first with ⟨c,d,cd,i,a,j,b,ct,dt,t,ht,tx,ty⟩ | ⟨idle,rfl,rfl⟩
  · have cx : Covers_d M c k x := ⟨i,a,ct,tx.1⟩
    rcases second with ⟨e,r,er,i',a',j',b',et,rt,s,hs,sx,sv⟩ | ⟨idle,_⟩
    · obtain ⟨rfl,rfl⟩ := match'.2 c d e r k x hx cd er cx ⟨i',a',et,sx.1⟩
      obtain ⟨_,rfl,rfl⟩ := tile_unique ct et
      obtain ⟨rfl,rfl,rfl⟩ := tile_unique dt rt
      have eq := injective Z hw power hs ht sx tx
      subst s
      have hj := (sizes match' (match'.1 c d cd).1 dt).2
      exact ⟨rfl,unique Z hw power ((hw.isOrdinal kp).transitive N hN j hj) hy hv ty sv⟩
    exact (idle c d cd cx).elim
  rcases second with ⟨c,d,cd,i,a,j,b,ct,_,t,_,tx,_⟩ | ⟨_,eq⟩
  · exact (idle c d cd ⟨i,a,ct,tx.1⟩).elim
  exact eq

theoremₛ exchange_symm (match' : Matching_d M P N H) (xy : Exchange_d pairs w P H k x l y) :
    Exchange_d pairs w P H l y k x := by
  rcases xy with ⟨c,d,cd,i,a,j,b,ct,dt,t,ht,tx,ty⟩ | ⟨idle,rfl,rfl⟩
  · exact .inl ⟨d,c,(match'.1 c d cd).1,j,b,i,a,dt,ct,t,ht,ty,tx⟩
  exact .inr ⟨idle,rfl,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
