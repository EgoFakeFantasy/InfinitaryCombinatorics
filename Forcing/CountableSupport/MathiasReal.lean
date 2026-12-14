import MathiasProper
import FactorAt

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
set_predicate Long_d / long_m (n p) in M :=
  ⟪∃ s a, kpair_sat_l(p, s, a) ∧ ∃ m ∈ s, n ∈ m⟫

variable (M : Structure.{u}) in
set_predicate Pure_d / pure_m (X p) in M :=
  ⟪∃ s a, kpair_sat_l(p, s, a) ∧ (a ⊆ X ∨ (∀ i ∈ a, ¬ i ∈ X))⟫

variable {ω A T top : M.Domain} {G : M.Domain → Prop}

include Z in
/-- Meet an internally definable dense class of conditions. -/
theorem meet (gen : Generic_d M A T A G) {n} (φ : UnarySchema n) (ρ : Env M n)
    (dense : ∀ p, M.mem p A → ∃ q, M.mem q A ∧ Entry_d M q p T ∧ φ.denote ρ q) :
    ∃ q, G q ∧ φ.denote ρ q := by
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  obtain_dep ⟨D, spec⟩ := ZF.separation_exists_d zf φ ρ A
  have hd : Dense_d M A T A (fun x => M.mem x D) p := by
    intro x hx
    obtain_dep ⟨q, hq, qx, h⟩ := dense x hx.1
    exact ⟨q, ⟨hq, fun eq => KP.mem_irrefl_d kp A (eq ▸ hq), qx⟩, (spec q).mpr ⟨hq, h⟩⟩
  obtain_dep ⟨q, hq, h⟩ := gen.meets p hp D hd
  exact ⟨q, hq, ((spec q).mp h).2⟩

/-- Extend by a prescribed reservoir point and discard the initial segment
through that point. The same choice is used to test separativity. -/
theorem append_point (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    {p s a m} (hp : M.mem p A) (ps : KPair_d M p s a)
    (pool : StemPool_d pairs ω s a) (hm : M.mem m a) :
    ∃ q r b, M.mem q A ∧ Entry_d M q p T ∧ KPair_d M q r b ∧ M.mem m r := by
  have mw := pool.2.1 m hm
  obtain_dep ⟨r, ins⟩ := KP.exists_insert kp s m
  obtain_dep ⟨u, succ, _⟩ := hw.1.2 m mw
  obtain_dep ⟨c, diff⟩ := KP.difference_exists_d kp u a
  have ord := hw.isOrdinal kp
  have am : Almost M ω a c := by
    refine ⟨m, mw, fun i hi mi => (diff i).mpr ⟨hi, ?_⟩⟩
    intro h
    rcases (succ i).mp h with im | eq
    · exact KP.mem_irrefl_d kp m ((ord.mem mw).transitive i im m mi)
    · exact KP.mem_irrefl_d kp m ((Z.1.eq_of_same_members i m eq) ▸ mi)
  obtain_dep ⟨b, hb, ba, bc⟩ := trim Z hw pool am
  have next : StemPool_d pairs ω r b := by
    refine ⟨fun i hi => ((ins i).mp hi).elim (pool.1 i) (fun eq => eq.symm ▸ mw),
      hb.2.1, ZF.finite_insert_l pairs zf hw pool.2.2.1 ins, hb.2.2.2.1, ?_⟩
    intro i hi j hj
    rcases (ins i).mp hi with h | e
    · exact hb.2.2.2.2 i h j hj
    subst i
    have no := ((diff j).mp (bc j hj)).2
    rcases ord.wellOrder.linear.compare m mw j (hb.2.1 j hj) with eq | mj | jm
    · exact (no ((succ j).mpr (Or.inr (fun x => (eq x).symm)))).elim
    · exact mj
    · exact (no ((succ j).mpr (Or.inl jm))).elim
  obtain_dep ⟨q, qr⟩ := (pairs).total r b
  have hq := (pos.1 q).mpr ⟨r, b, qr, next⟩
  refine ⟨q, r, b, hq, (pos.2.2.1 q p).mpr ⟨hq, hp, r, b, s, a, qr, ps,
    fun i hi => (ins i).mpr (Or.inl hi), ba, ?_⟩,
    qr, (ins m).mpr (Or.inr rfl)⟩
  intro i hi
  rcases (ins i).mp hi with old | e
  · exact Or.inl old
  · exact Or.inr (e.symm ▸ hm)

theorem long (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (gen : Generic_d M A T A G) {n} (hn : M.mem n ω) :
    ∃ q, G q ∧ Long_d M n q := by
  let ρ := (Definable.nilEnv n).push n
  let φ : UnarySchema 1 := { code := closedₛ long_m (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Long_d M n q :=
    readₛ long_sat_l M Z.1 (ρ.push q) (.bound 1) .newest
  suffices ∃ q, G q ∧ φ.denote ρ q by
    obtain_dep ⟨q, hq, h⟩ := this
    exact ⟨q, hq, (read q).mp h⟩
  apply meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨m, hm, nm⟩ := pool.2.2.2.1 n hn
  obtain_dep ⟨q, r, b, hq, qp, qr, mr⟩ := append_point Z hw pos hp ps pool hm
  exact ⟨q, hq, qp, (read q).mpr ⟨r, b, qr, m, mr, nm⟩⟩

theorem thin_side (hw : M.IsOmega ω) (X : M.Domain) {s a}
    (pool : StemPool_d pairs ω s a) :
    ∃ b, StemPool_d pairs ω s b ∧ M.MemberSubset b a ∧
      (M.MemberSubset b X ∨ ∀ i, M.mem i b → ¬ M.mem i X) := by
  obtain_dep ⟨c, inter⟩ := KP.intersection_exists_d kp a X
  by_cases big : ∀ i, M.mem i ω → ∃ m, M.mem m c ∧ M.mem i m
  · have sub : M.MemberSubset c a := fun m hm => ((inter m).mp hm).1
    exact ⟨c, ⟨pool.1, fun m hm => pool.2.1 m (sub m hm), pool.2.2.1, big,
      fun i hi j hj => pool.2.2.2.2 i hi j (sub j hj)⟩, sub,
      Or.inl (fun m hm => ((inter m).mp hm).2)⟩
  obtain_dep ⟨i, no⟩ := Classical.not_forall.mp big
  obtain_dep ⟨hi, none⟩ := Classical.not_imp.mp no
  obtain_dep ⟨d, diff⟩ := KP.difference_exists_d kp X a
  have am : Almost M ω a d := ⟨i, hi, fun m hm im => (diff m).mpr
    ⟨hm, fun mx => none ⟨m, (inter m).mpr ⟨hm, mx⟩, im⟩⟩⟩
  obtain_dep ⟨b, hb, ba, bd⟩ := trim Z hw pool am
  exact ⟨b, hb, ba, Or.inr (fun m hm => ((diff m).mp (bd m hm)).2)⟩

theorem pure (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (gen : Generic_d M A T A G) (X : M.Domain) :
    ∃ q, G q ∧ Pure_d M X q := by
  let ρ := (Definable.nilEnv X).push X
  let φ : UnarySchema 1 := { code := closedₛ pure_m (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Pure_d M X q :=
    readₛ pure_sat_l M Z.1 (ρ.push q) (.bound 1) .newest
  suffices ∃ q, G q ∧ φ.denote ρ q by
    obtain_dep ⟨q, hq, h⟩ := this
    exact ⟨q, hq, (read q).mp h⟩
  apply meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨b, hb, ba, h⟩ := thin_side Z hw X pool
  obtain_dep ⟨q, qs⟩ := (pairs).total s b
  have hq := (pos.1 q).mpr ⟨s, b, qs, hb⟩
  exact ⟨q, hq, (pos.2.2.1 q p).mpr ⟨hq, hp, s, b, s, a, qs, ps, fun _ h => h, ba,
    fun _ h => Or.inl h⟩, (read q).mpr ⟨s, b, qs, h⟩⟩

variable (M : Structure.{u}) in
set_predicate InStem_d / inStem_m (H i) in M :=
  ⟪∃ p ∈ H, ∃ s a, kpair_sat_l(p, s, a) ∧ i ∈ s⟫

/-- Membership in the generic union is witnessed by a stem. Every
generic condition controls the tail of that union by its reservoir. -/
theorem real {N : Structure.{u}} (Z' : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Poset_d pairs ω A T top)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H)) :
    ∃ Y, N.MemberSubset Y (j ω) ∧
      (∀ n, N.mem n (j ω) → ∃ m, N.mem m Y ∧ N.mem n m) ∧
      ∀ p s a, N.mem (j p) H → KPair_d M p s a → Almost N (j ω) Y (j a) := by
  let ρ := (Definable.nilEnv H).push H
  let φ : UnarySchema 1 := { code := closedₛ inStem_m (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ InStem_d N H i :=
    readₛ inStem_sat_l N Z'.1 (ρ.push i) (.bound 1) .newest
  obtain_dep ⟨Y, hy⟩ := ZF.separation_exists_d (ZFC.models_zf_l Z') φ ρ (j ω)
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have data {p s a} (hp : N.mem (j p) H) (ps : KPair_d M p s a) : StemPool_d pairs ω s a := by
    obtain_dep ⟨u, b, pu, pool⟩ := (pos.1 p).mp (gen.proper p hp).1
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps pu
    exact pool
  refine ⟨Y, fun i hi => ((hy i).mp hi).1, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := (full ω n).mp hn
    obtain_dep ⟨p, hp, s, a, ps, m, ms, im⟩ := long Z hw pos gen hi
    exact ⟨j m, (hy _).mpr ⟨mem.mpr ((data hp ps).1 m ms),
      (read _).mpr ⟨j p, hp, j s, j a, image_kpair_l j full ps, mem.mpr ms⟩⟩, mem.mpr im⟩
  intro p s a hp ps
  have pool := data hp ps
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨n, hn, _⟩ := pool.2.2.2.1 o ho
  refine ⟨j n, mem.mpr (pool.2.1 n hn), ?_⟩
  intro m hm nm
  obtain ⟨i, hi, rfl⟩ := (full ω m).mp ((hy _).mp hm).1
  obtain_dep ⟨x, hx, v, w, xv, iv⟩ := (read _).mp ((hy _).mp hm).2
  obtain ⟨q, hq, rfl⟩ := (full A x).mp (sub x hx)
  obtain_dep ⟨t, c, qt, _⟩ := (pos.1 q).mp hq
  obtain ⟨rfl, rfl⟩ := kpair_injective_l N (image_kpair_l j full qt) xv
  obtain_dep ⟨r, _, rp, rq⟩ := gen.directed p q hp hx
  obtain_dep ⟨_, _, u, d, s', a', ru, ps', _, _, add⟩ := (pos.2.2.1 r p).mp rp
  obtain_dep ⟨_, _, u', d', t', c', ru', qt', inc, _, _⟩ := (pos.2.2.1 r q).mp rq
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M qt qt'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ru ru'
  rcases add i (inc i (mem.mp iv)) with old | new
  · exact (KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive n (mem.mp nm) i
      (pool.2.2.2.2 i old n hn))).elim
  · exact mem.mpr new

end Mathias

end InfinitaryCombinatorics.CountableSupport
