import DenseMinima
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! Existence and comparison of the least cardinals 𝔭 ≤ 𝔥 ≤ cf(𝔰).
The upper bound for 𝔥 uses the internal cofinal sequence for 𝔰. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate PSize_d / pSize_m (w a) in M using I :=
  ⟪∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,a) ∧ sp_p_witness_sat_l(w,S)⟫

private set_predicate HSize_d / hSize_m (w a) in M using I :=
  ⟪∃ G, Formula.satisfies_cardinalLessOrEqual_iff(G,a) ∧ miss_sat_l(w,G)⟫
end

/-- Minimizing a definable upper bound produces an initial ordinal.
The witness property stays unchanged. -/
theoremₛ least_size {W : M.Domain → Prop} {n} (φ : UnarySchema n) (ρ : Env M n)
    (read : ∀ a, φ.denote ρ a ↔ ∃ F, M.CardinalLessOrEqual pairs F a ∧ W F)
    (ord : M.IsOrdinal α) (cap : ∃ F, M.CardinalLessOrEqual pairs F α ∧ W F) :
    ∃ β, LeastSize pairs β W := by
  obtain_dep ⟨β,bo,h,min⟩ := ZF.ordinal_min_l zf φ ρ ord ((read α).mpr cap)
  obtain_dep ⟨F,⟨f,hf⟩,good⟩ := (read β).mp h
  have low a lt X size ok := min a lt ((read a).mpr ⟨X,size,ok⟩)
  refine ⟨β,⟨bo,?_⟩,⟨F,⟨f,hf⟩,good⟩,low⟩
  intro a lt eq
  obtain_dep ⟨i,hi⟩ := eq.symm zf pairs
  exact low a lt F (ZF.exists_compositionInjection zf pairs hf hi.1) good

theoremₛ large {W : M.Domain → Prop} (hw : M.IsOmega w) (num : LeastSize pairs α W)
    (no : ∀ F, M.CardinalLessOrEqual pairs F w → ¬ W F) : M.mem w α := by
  suffices ¬ M.MemberSubset α w by
    rcases KP.ordinal_trichotomy_l kp (hw.isOrdinal kp) num.1.1 with e | lt | gt
    · subst α
      exact (this (fun _ h => h)).elim
    · exact lt
    exact (this ((hw.isOrdinal kp).transitive.memberSubset gt)).elim
  intro sub
  obtain_dep ⟨F,⟨i,hi⟩,ok⟩ := num.2.1
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs sub
  exact no F (ZF.exists_compositionInjection zf pairs hi hj) ok

theoremₛ p_large (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (num : PAt_d pairs w p) :
    M.mem w p := large Z (W := Sp_p_witness_d pairs w) hw num
  (fun _ count => (small_families Z hw power count).1)

theoremₛ h_large (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (num : HAt_d pairs w h) :
    M.mem w h := large Z (W := Miss_d pairs w) hw num
  (fun _ count => (small_families Z hw power count).2)

theoremₛ p_le_h (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (pn : PAt_d pairs w p) (hn : HAt_d pairs w h) : p = h ∨ M.mem p h := by
  rcases KP.ordinal_trichotomy_l kp pn.1.1 hn.1.1 with e | lt | gt
  · exact .inl e
  · exact .inr lt
  obtain_dep ⟨G,cap,miss⟩ := hn.2.1
  have wh := h_large Z hw power hn
  obtain_dep ⟨S,small,ps⟩ := centered_of_miss Z hw
    ⟨hn.1,ZF.exists_inclusionInjection zf pairs (hn.1.1.transitive.memberSubset wh)⟩ cap miss
  exact (pn.2.2 h gt S small ps).elim

theoremₛ h_le_cf_s (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (hn : HAt_d pairs w h) (sn : Values.SplitLeast_d pairs w s)
    (cf : M.IsCofinality pairs α s) : h = α ∨ M.mem h α := by
  rcases KP.ordinal_trichotomy_l kp hn.1.1 cf.1.1 with e | lt | gt
  · exact .inl e
  · exact .inr lt
  obtain ⟨card,sp⟩ := (split_number Z hw power s).mp sn
  obtain_dep ⟨G,cap,empty⟩ := sp_h_le_cf_s_l pairs Z hw power card sp cf
  exact (hn.2.2 α gt G cap (missed Z hw empty)).elim

theoremₛ existence (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ p h s α, PAt_d pairs w p ∧ HAt_d pairs w h ∧ Values.SplitLeast_d pairs w s ∧
      M.IsCofinality pairs α s := by
  obtain_dep ⟨s,card,sp,_⟩ := sp_s_exists_l pairs Z hw power
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨card,ZF.exists_inclusionInjection zf pairs
      (card.1.transitive.memberSubset (sp_s_gt_omega_l pairs Z hw power card sp))⟩
  obtain_dep ⟨α,cf⟩ := ZF.cofinality_exists_l pairs zf lim
  obtain_dep ⟨G,size,empty⟩ := sp_h_le_cf_s_l pairs Z hw power card sp cf
  have miss := missed Z hw empty
  have inf : M.IsInfiniteCardinal pairs w α :=
    ⟨cf.1,ZF.exists_inclusionInjection zf pairs
      (cf.1.1.transitive.memberSubset (sp_s_cf_gt_omega_l pairs Z hw power sp cf))⟩
  obtain_dep ⟨S,small,ps⟩ := centered_of_miss Z hw inf size miss
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := { code := closedₛ pSize_m (.bound 1) .newest }
  let ψ : UnarySchema 1 := { code := closedₛ hSize_m (.bound 1) .newest }
  have rp a : φ.denote ρ a ↔ PSize_d pairs w a :=
    readₛ pSize_sat_l pairs Z.1 (ρ.push a) (.bound 1) .newest
  have rh a : ψ.denote ρ a ↔ HSize_d pairs w a :=
    readₛ hSize_sat_l pairs Z.1 (ρ.push a) (.bound 1) .newest
  obtain_dep ⟨p,pn⟩ := least_size Z (W := Sp_p_witness_d pairs w) φ ρ rp cf.1.1 ⟨S,small,ps⟩
  obtain_dep ⟨h,hn⟩ := least_size Z (W := Miss_d pairs w) ψ ρ rh cf.1.1 ⟨G,size,miss⟩
  exact ⟨p,h,s,α,pn,hn,(split_number Z hw power s).mpr ⟨card,sp⟩,cf⟩

end Characteristics

end InfinitaryCombinatorics.CountableSupport
