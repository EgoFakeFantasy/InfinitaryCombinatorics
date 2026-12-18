import TowerCoinitial
import GuardrailCofinal

/-! An unbounded pair coloring. The pigeonhole argument uses κ⁺, not regularity of p. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

open Guardrail

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Palette_d / palette_m (κ δ j f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,j,κ) ∧
    (j ∈ δ → Formula.satisfies_isInjectionFromTo_iff(f,j,κ))⟫

/-- On the initial κ⁺ columns choose injections j → κ. Beyond them
ordinary functions suffice, since the final collision takes place below κ⁺. -/
structure Colors (I : kpair_convention_l.Interpretation M) (p κ C : M.Domain) : Prop where
  single : ∀ j i x y, Seen_d M C j i x → Seen_d M C j i y → x = y
  label : ∀ i j, M.mem j p → M.mem i j → ∃ l, M.mem l κ ∧ Seen_d M C j i l
  collide : ∀ T, (∀ i, M.mem i p → ∃ k, M.mem k κ ∧ Entry_d M i k T) →
    ∃ i j k l, M.mem i p ∧ M.mem j p ∧ M.mem i j ∧ M.mem k κ ∧
      Entry_d M i k T ∧ Entry_d M j k T ∧ Seen_d M C j i l ∧ M.MemberSubset k l

private theoremₛ block (reg : M.IsRegularCardinal pairs δ)
    (kc : M.IsCardinal pairs κ) (lt : M.mem κ δ) (co : Often_d M δ B) :
    ∃ j X, M.mem j B ∧ sub X B ∧ sub X j ∧ card κ X := by
  have large : ¬ card B κ := by
    intro sz
    obtain_dep ⟨a,ha,low⟩ := regular_cut Z reg lt co.1 sz
    obtain_dep ⟨i,hi,ai⟩ := co.2 a ha
    exact KP.mem_irrefl_d kp a ((reg.1.1.mem ha).transitive i (low i hi) a ai)
  obtain_dep ⟨c,count⟩ := ZFC.cardinal_rep_l pairs Z B
  have kb : card κ B := by
    obtain_dep ⟨g,bg⟩ := count.2
    rcases KP.ordinal_trichotomy_l kp kc.1 count.1.1 with eq | less | more
    · exact eq.symm ▸ (show card c B from ⟨g,bg.1⟩)
    · exact trans_card Z (ZF.exists_inclusionInjection zf pairs
        (count.1.1.transitive.memberSubset less)) ⟨g,bg.1⟩
    obtain_dep ⟨f,bf⟩ := count.2.symm zf pairs
    exact (large (trans_card Z ⟨f,bf.1⟩ (ZF.exists_inclusionInjection zf pairs
      (kc.1.transitive.memberSubset more)))).elim
  obtain_dep ⟨g,inj⟩ := kb
  have fn : func g κ δ := ⟨inj.1.1,inj.1.2.1,fun a ha =>
    (inj.1.2.2 a ha).imp fun x hx => ⟨co.1 x hx.1,hx.2⟩⟩
  obtain_dep ⟨b,hb,low⟩ := bound_range Z reg lt (self_card Z κ) fn
  obtain_dep ⟨j,hj,bj⟩ := co.2 b hb
  obtainₛ X,ran := ⟪ranₛ(g)⟫
  refine ⟨j,X,hj,?_,?_,g,⟨inj.1.1,inj.1.2.1,?_⟩,inj.2⟩
  · exact fun x hx => ((ran x).mp hx).elim fun _ h => inj.1.output_mem_of_pairMember h
  · exact fun x hx => ((ran x).mp hx).elim fun i ix =>
      (reg.1.1.mem (co.1 _ hj)).transitive b bj x (low i x ix)
  exact fun i hi => (inj.1.2.2 i hi).imp fun x hx => ⟨(ran x).mpr ⟨i,hx.2⟩,hx.2⟩

private theoremₛ high_label (kc : M.IsCardinal pairs κ) (hk : M.mem k κ)
    (xj : sub X j) (size : card κ X) (inj : M.IsSetInjectionFromTo pairs f j κ) :
    ∃ i l, M.mem i X ∧ ent i l f ∧ sub k l := by
  apply Classical.byContradiction
  intro no
  obtainₛ g,rest := ⟪f ↾ X⟫ using pairs
  have small : card X k := by
    refine ⟨g,⟨rest.isSetFunction inj.1.1,rest.isDomainOf inj.1.2.1 xj,?_⟩,
      fun i j a ia ja => inj.2 i j a ((rest.2 i a).mp ia).2 ((rest.2 j a).mp ja).2⟩
    intro i hi
    obtain_dep ⟨l,hl,il⟩ := inj.1.2.2 i (xj i hi)
    refine ⟨l,?_,(rest.2 i l).mpr ⟨hi,il⟩⟩
    rcases kc.1.compare_eq_l Z.1 hk hl with rfl | lt | gt
    · exact (no ⟨i,_,hi,il,fun _ => id⟩).elim
    · exact (no ⟨i,l,hi,il,(kc.1.mem hl).transitive.memberSubset lt⟩).elim
    exact gt
  exact kc.2 k hk (ZF.equinumerous_of_cardinalLessOrEqual zf pairs
    (ZF.exists_inclusionInjection zf pairs (kc.1.transitive.memberSubset hk)) (trans_card Z size small))

theoremₛ colors (hw : M.IsOmega w) (pc : M.IsCardinal pairs p)
    (big : M.IsInfiniteCardinal pairs w κ) (lt : M.mem κ p) : ∃ C, Colors pairs p κ C := by
  obtain_dep ⟨δ,nxt⟩ := ZF.exists_hartogsNumber zf pairs κ
  have reg := ZFC.hartogs_regular_l pairs Z hw big nxt
  have kd := (nxt.2 κ big.1.1).mpr (self_card Z κ)
  have dp : sub δ p := by
    rcases KP.ordinal_trichotomy_l kp nxt.1 pc.1 with eq | small | more
    · exact eq ▸ fun _ => id
    · exact pc.1.transitive.memberSubset small
    exact (pc.2 κ lt (ZF.equinumerous_of_cardinalLessOrEqual zf pairs
      (ZF.exists_inclusionInjection zf pairs (pc.1.transitive.memberSubset lt))
      ((nxt.2 p pc.1).mp more))).elim
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    (show M.IsInfiniteCardinal pairs w δ from ⟨reg.1,trans_card Z big.2
      (ZF.exists_inclusionInjection zf pairs (nxt.1.transitive.memberSubset kd))⟩)
  obtain_dep ⟨o,ho⟩ := (ZF.infiniteCardinal_isLimitOrdinal zf pairs hw
    (ZF.omega_cardinal_l pairs zf hw) big).2.1
  let ρ := ((Definable.nilEnv w).push κ).push δ
  let φ : BinarySchema 2 := {
    code := closedₛ palette_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j f : φ.denote ρ j f ↔ Palette_d pairs κ δ j f :=
    readₛ palette_sat_l pairs Z.1 ((ρ.push j).push f)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,C,fc,good⟩ := ZFC.collect_choice_l pairs Z φ ρ p (by
    intro j hj
    by_cases jd : M.mem j δ
    · obtain_dep ⟨f,inj⟩ := (nxt.2 j (pc.1.mem hj)).mp jd
      exact ⟨f,(rel j f).mpr ⟨inj.1,fun _ => inj⟩⟩
    obtain_dep ⟨f,fn,_⟩ := ZF.exists_constantFunction zf pairs (source := j) ho
    exact ⟨f,(rel j f).mpr ⟨fn,fun a => (jd a).elim⟩⟩)
  have ok j f (jf : ent j f C) := (rel j f).mp (good j f jf)
  refine ⟨C,?_,?_,?_⟩
  · rintro j i x y ⟨f,jf,ix⟩ ⟨g,jg,iy⟩
    have eq := fc.1.2 j f g jf jg
    subst g
    exact (ok j f jf).1.1.2 i x y ix iy
  · intro i j hj ij
    obtain_dep ⟨f,_,jf⟩ := fc.2.2 j hj
    obtain_dep ⟨l,hl,il⟩ := (ok j f jf).1.2.2 i ij
    exact ⟨l,hl,f,jf,il⟩
  intro T hit
  have co : Often_d M δ δ := ⟨fun _ => id,lim.2.2⟩
  obtain_dep ⟨k,B,hk,hb,same⟩ := pigeonhole Z reg kd (self_card Z κ) co (T := T)
    (fun i hi => hit i (dp i hi))
  obtain_dep ⟨j,X,hj,xb,xj,cap⟩ := block Z reg big.1 kd hb
  obtain_dep ⟨f,_,jf⟩ := fc.2.2 j (dp j (hb.1 j hj))
  obtain_dep ⟨i,l,hi,il,kl⟩ := high_label Z big.1 hk xj cap ((ok j f jf).2 (hb.1 j hj))
  exact ⟨i,j,k,l,dp i (hb.1 i (xb i hi)),dp j (hb.1 j hj),xj i hi,hk,(same i (xb i hi)).2,
    (same j hj).2,⟨f,jf,il⟩,kl⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
