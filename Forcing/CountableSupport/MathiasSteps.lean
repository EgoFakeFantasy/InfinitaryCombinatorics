import Mathias
import LabelledClub
import YesMetaZFC.SetTheory.BinaryWitnessClub
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.Ord.FirstCrossing

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable (M : Structure.{u}) in
set_predicate Lists_d / lists_m (f t) in M :=
  ⟪∀ x, x ∈ t ↔ ∃ i, entry_sat_l(i, x, f)⟫

variable (M : Structure.{u}) in
set_predicate Thin_d / thin_m (p q) in M :=
  ⟪∃ s a t c, kpair_sat_l(p, s, a) ∧ kpair_sat_l(q, t, c) ∧ c ⊆ a⟫

variable (M : Structure.{u}) in
set_predicate Hit_d / hit_m (D q d) in M :=
  ⟪d ∈ D ∧ ∃ t b c, kpair_sat_l(q, t, b) ∧ kpair_sat_l(d, t, c) ∧ b ⊆ c⟫

variable (M : Structure.{u}) in
set_predicate Reply_d / reply_m (A f p D q) in M :=
  ⟪q ∈ A ∧ thin_sat_l(p, q) ∧ (∃ t b, kpair_sat_l(q, t, b) ∧ lists_sat_l(f, t)) ∧
    ∃ d, hit_sat_l(D, q, d)⟫

variable (M : Structure.{u}) in
set_predicate Step_d / step_m (A J i p q) in M :=
  ⟪thin_sat_l(p, q) ∧ ∀ k f D, entry_sat_l(k, i, J) → kpair_sat_l(k, f, D) →
    (∃ y, reply_sat_l(A, f, p, D, y)) → reply_sat_l(A, f, p, D, q)⟫

variable (M : Structure.{u}) in
set_predicate Codes_d / codes_m (ω S t) in M :=
  ⟪t ⊆ ω → (∃ f ∈ S, lists_sat_l(f, t))⟫

/-- Internally finite stems are covered by the countable label space.
Repetitions in a list are harmless. -/
theorem stem_code {ω S t} (hw : M.IsOmega ω) (space : Fseq_space_d pairs ω ω S)
    (sub : M.MemberSubset t ω) (fin : Finite_d pairs ω t) : ∃ f, M.mem f S ∧ Lists_d M f t := by
  let ρ := (Definable.nilEnv ω |>.push ω).push S
  let φ : UnarySchema 2 := { code := closedₛ codes_m (.bound 2) (.bound 1) .newest }
  have read x : φ.denote ρ x ↔ Codes_d M ω S x :=
    readₛ codes_sat_l M Z.1 (ρ.push x) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ t from (read t).mp h sub
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ t fin
  · intro E empty
    apply (read E).mpr
    intro _
    obtain_dep ⟨o, ho, hoω⟩ := hw.1.1
    have hf : M.IsSetFunctionFromTo pairs o o ω :=
      ⟨(Structure.IsSequenceOfLength.empty pairs ho).2.1,
        (Structure.IsSequenceOfLength.empty pairs ho).2.2, fun i hi => (ho i hi).elim⟩
    refine ⟨o, (space o).mpr ⟨o, hoω, hf⟩, fun x => ⟨fun hx => (empty x hx).elim, ?_⟩⟩
    rintro ⟨i, hi⟩
    exact (ho i (hf.input_mem_of_pairMember hi)).elim
  · intro X a Y _ ih ins
    apply (read Y).mpr
    intro hy
    obtain_dep ⟨f, hf, list⟩ := (read X).mp ih (fun x hx => hy x ((ins x).mpr (Or.inl hx)))
    obtain_dep ⟨n, hn, fn⟩ := (space f).mp hf
    obtain_dep ⟨m, g, hm, gn, last⟩ := ZF.fseq_end_exists_l pairs zf hw hn fn
      (hy a ((ins a).mpr (Or.inr rfl)))
    refine ⟨g, (space g).mpr ⟨m, hm, gn⟩, fun x => (ins x).trans ?_⟩
    have edge := Fseq_end_d.entries_l pairs Z.1 last fn.2.1
    constructor
    · rintro (hx | rfl)
      · obtain ⟨i, hi⟩ := (list x).mp hx
        exact ⟨i, (edge i x).mpr (Or.inl hi)⟩
      · exact ⟨n, (edge n _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨i, hi⟩
      exact ((edge i x).mp hi).elim (fun h => Or.inl ((list x).mpr ⟨i, h⟩)) (fun h => Or.inr h.2)

variable {ω A T top S N : M.Domain}

def Closed (A S N : M.Domain) : Prop :=
  (∀ f p D, M.mem f S → M.mem p N → M.mem D N →
    (∃ q, Reply_d M A f p D q) → ∃ q, M.mem q N ∧ Reply_d M A f p D q) ∧
  ∀ D q, M.mem D N → M.mem q N → M.MemberSubset D A →
    (∃ d, Hit_d M D q d) → ∃ d, M.mem d N ∧ Hit_d M D q d

theorem club (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual pairs S ω)
    {X} (inc : M.MemberSubset A X) :
    ∃ C, Cc_club_d pairs ω X C ∧ ∀ N, M.mem N C → Closed (M := M) A S N := by
  let ρ := (Definable.nilEnv A).push A
  let φ : UnarySchema (1+1+2) := {
    code := closedₛ reply_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have r f p D q : φ.denote (((ρ.push f).push p).push D) q ↔ Reply_d M A f p D q :=
    readₛ reply_sat_l M Z.1 ((((ρ.push f).push p).push D).push q)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ψ : UnarySchema (0+2) := { code := closedₛ hit_m (.bound 2) (.bound 1) .newest }
  have hit D q d : ψ.denote (((Definable.nilEnv A).push D).push q) d ↔ Hit_d M D q d :=
    readₛ hit_sat_l M Z.1 ((((Definable.nilEnv A).push D).push q).push d) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C, hc, _⟩ := ZFC.cc_all_l pairs Z hw X
  obtain_dep ⟨V, hv, reply⟩ := labelled_club pairs Z hw small hc φ ρ
  obtain_dep ⟨K, hk, wit⟩ := ZFC.bw_club_l pairs Z hw hv ψ (Definable.nilEnv A)
  refine ⟨K, hk, fun N hn => ⟨?_, ?_⟩⟩
  · rintro f p D hf hp hd ⟨q, hq⟩
    obtain_dep ⟨y, hy, h⟩ := (reply N (wit N hn).1).2 f p D hf hp hd
      ⟨q, inc q hq.1, (r f p D q).mpr hq⟩
    exact ⟨y, hy, (r f p D y).mp h⟩
  · rintro D q hd hq sub ⟨d, h⟩
    obtain_dep ⟨y, hy, a⟩ := (wit N hn).2 D q hd hq ⟨d, inc d (sub d h.1), (hit D q d).mpr h⟩
    exact ⟨y, hy, (hit D q y).mp a⟩

theorem thin_sub {p q s t a b : M.Domain} (h : Thin_d M p q)
    (hp : KPair_d M p s a) (hq : KPair_d M q t b) : M.MemberSubset b a := by
  obtain_dep ⟨_, _, _, _, ps, qt, sub⟩ := h
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp ps
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq qt
  exact sub

/-- The schedule is an injection. Unused slots leave the current condition
unchanged. A required slot changes the stem freely and thins the pool. -/
theorem schedule (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (small : M.CardinalLessOrEqual pairs S ω) (count : M.CardinalLessOrEqual pairs N ω)
    (closed : Closed (M := M) A S N) {p} (hp : M.mem p A) (pn : M.mem p N) :
    ∃ P F, M.IsSetFunctionFromTo pairs F ω P ∧ M.MemberSubset P A ∧ M.MemberSubset P N ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p F) ∧
      (∀ i j x y, M.mem i j → Entry_d M i x F → Entry_d M j y F → Thin_d M x y) ∧
      ∀ f D, M.mem f S → M.mem D N → ∃ i j x y, Entry_d M i x F ∧ Entry_d M j y F ∧
        ((∃ q, Reply_d M A f x D q) → Reply_d M A f x D y) := by
  classical
  obtain_dep ⟨P, meet⟩ := KP.intersection_exists_d kp A N
  have pa : M.MemberSubset P A := fun x hx => ((meet x).mp hx).1
  have pn' : M.MemberSubset P N := fun x hx => ((meet x).mp hx).2
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs S N
  obtain_dep ⟨J, inj⟩ := ZF.countable_product_l pairs zf hw small count prod
  let ρ := ((Definable.nilEnv A).push A).push J
  let φ : UnarySchema (2+2) := {
    code := closedₛ step_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i x y : φ.denote ((ρ.push i).push x) y ↔ Step_d M A J i x y :=
    readₛ step_sat_l M Z.1 (((ρ.push i).push x).push y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, zero, next⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw
    ((meet p).mpr ⟨hp, pn⟩) (by
      intro i x _ hx
      by_cases need : ∃ k f D q, Entry_d M k i J ∧ KPair_d M k f D ∧ Reply_d M A f x D q
      · obtain_dep ⟨k, f, D, q, ki, pair, rep⟩ := need
        obtain_dep ⟨g, hg, E, he, ke⟩ := (prod k).mp (inj.1.input_mem_of_pairMember ki)
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair ke
        obtain_dep ⟨y, yn, ry⟩ := closed.1 f x D hg (pn' x hx) he ⟨q, rep⟩
        refine ⟨y, (meet y).mpr ⟨ry.1, yn⟩, (read i x y).mpr ⟨ry.2.1, ?_⟩⟩
        intro l g E li lg _
        have eq := inj.2 k l i ki li
        subst l
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair lg
        exact ry
      · obtain_dep ⟨s, a, pair, _⟩ := (pos.1 x).mp (pa x hx)
        refine ⟨x, hx, (read i x x).mpr ⟨⟨s, a, s, a, pair, pair, fun _ h => h⟩, ?_⟩⟩
        rintro k f D ki kf ⟨q, rq⟩
        exact (need ⟨k, f, D, q, ki, kf, rq⟩).elim)
  let ψ : BinarySchema 0 := { code := closedₛ thin_m (.bound 1) .newest }
  have rel x y : ψ.denote (Definable.nilEnv A) x y ↔ Thin_d M x y :=
    readₛ thin_sat_l M Z.1 (((Definable.nilEnv A).push x).push y) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv A) hw fn (by
    intro x y z _ _ _ xy yz
    obtain_dep ⟨s, a, t, b, xs, yt, ba⟩ := (rel x y).mp xy
    obtain_dep ⟨u, c, v, d, yu, zv, dc⟩ := (rel y z).mp yz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M yt yu
    exact (rel x z).mpr ⟨s, a, v, d, xs, zv, fun n hn => ba n (dc n hn)⟩)
    (fun i j x y ij ix jy => (rel x y).mpr ((read i x y).mp (next i j x y ij ix jy)).1)
  refine ⟨P, F, fn, pa, pn', zero, fun i j x y ij ix jy =>
    (rel x y).mp (chain i j x y ij ix jy), ?_⟩
  intro f D hf hd
  obtain_dep ⟨k, pair⟩ := (pairs).total f D
  obtain_dep ⟨i, hi, ki⟩ := inj.1.2.2 k ((prod k).mpr ⟨f, hf, D, hd, pair⟩)
  obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x, _, ix⟩ := fn.2.2 i hi
  obtain_dep ⟨y, _, jy⟩ := fn.2.2 j hj
  exact ⟨i, j, x, y, ix, jy, ((read i x y).mp (next i j x y succ ix jy)).2 k f D ki pair⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
