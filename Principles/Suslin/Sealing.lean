import Construction

/-! Bound the heights and codes of witnesses level by level. At a closure
point the diamond guess for a dense set is dense in the partial tree. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


section
variable (M : Structure.{u})

set_predicate Witness[M] / witness_m (ω E F U j n b) in M :=
  ⟪∃ x, kpair_sat_l(x, j, n) ∧ ∃ y ∈ U, Extends(F, y, x) ∧
    ∃ h ∈ b, Lev(ω, y, h) ∧ ∃ c ∈ b, entry_sat_l(y, c, E)⟫

set_predicate Covers[M] / covers_m (ω E F U j b) in M :=
  ⟪∀ n ∈ ω, Witness(ω, E, F, U, j, n, b)⟫

set_predicate Marked[M] / marked_m (E U c) in M :=
  ⟪∃ y ∈ U, entry_sat_l(y, c, E)⟫

end

def Dense (M : Structure.{u}) (P F U : M.Domain) : Prop :=
  M.MemberSubset U P ∧ ∀ x, M.mem x P → ∃ y, M.mem y U ∧ Extends M F y x

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {ω κ P E D F i r B : M.Domain}
include C

variable {U V : M.Domain}

theorem witnessClub (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (hp : Earlier M ω κ P) (code : M.IsSetInjectionFromTo I E P κ)
    (d : Dense M P F U) :
    ∃ A, ClubIn A κ ∧ ∀ i, M.mem i A →
      M.IsLimitOrdinal i ∧ ∀ j, M.mem j i → Covers M ω E F U j i := by
  obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I ω
  have wc := ZF.omega_cardinal_l I Z hw
  have wk := (hk.2 ω wc.1).mpr ⟨g, hg.1⟩
  have reg := ZFC.hartogs_regular_l I C hw ⟨wc, g, hg.1⟩ hk
  have lim := reg.isLimitOrdinal
  have up {h c} (hh : M.mem h κ) (hc : M.mem c κ) :
      ∃ b, M.mem b κ ∧ M.mem h b ∧ M.mem c b := by
    rcases hk.1.wellOrder.linear.compare h hh c hc with eq | lt | gt
    · have := C.1.eq_of_same_members h c eq
      subst c
      obtain_dep ⟨b, hb, h'⟩ := lim.2.2 h hh
      exact ⟨b, hb, h', h'⟩
    · obtain_dep ⟨b, hb, cb⟩ := lim.2.2 c hc
      exact ⟨b, hb, (hk.1.mem hb).transitive c cb h lt, cb⟩
    · obtain_dep ⟨b, hb, h'⟩ := lim.2.2 h hh
      exact ⟨b, hb, h', (hk.1.mem hb).transitive h h' c gt⟩
  have mono j n {a b} (sub : M.MemberSubset a b) (w : Witness M ω E F U j n a) :
      Witness M ω E F U j n b := by
    obtain_dep ⟨x, pair, y, hy, yx, h, ha, yh, c, ca, yc⟩ := w
    exact ⟨x, pair, y, hy, yx, h, sub h ha, yh, c, sub c ca, yc⟩
  let ρ : Env M 4 := ⟨fun i => [ω,E,F,U].get i, fun _ => ω⟩
  let φ : BinarySchema 4 := {
    code := closedₛ covers_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat j b : φ.denote ρ j b ↔ Covers M ω E F U j b := readₛ covers_sat_l M C.1 ..
  have total j (hj : M.mem j κ) : ∃ b, M.mem b κ ∧ φ.denote ρ j b := by
    let σ : Env M 5 := ⟨fun k => [ω,E,F,U,j].get k, fun _ => ω⟩
    let ψ : BinarySchema 5 := {
      code := closedₛ witness_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
    have read n b : ψ.denote σ n b ↔ Witness M ω E F U j n b := readₛ witness_sat_l M C.1 ..
    have all n (hn : M.mem n ω) : ∃ b, M.mem b κ ∧ ψ.denote σ n b := by
      obtain ⟨x, pair⟩ := I.total j n
      obtain_dep ⟨y, hy, yx⟩ := d.2 x ((hp x).mpr ⟨j, hj, n, hn, pair⟩)
      obtain_dep ⟨h, hh, yh⟩ := (hp y).mp (d.1 y hy)
      obtain_dep ⟨c, hc, yc⟩ := code.1.2.2 y (d.1 y hy)
      obtain_dep ⟨b, hb, h', c'⟩ := up hh hc
      exact ⟨b, hb, (read n b).mpr ⟨x, pair, y, hy, yx, h, h', yh, c, c', yc⟩⟩
    obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C ψ σ all
    obtain_dep ⟨b, hb, range⟩ := ZF.ord_range_bound_l I Z reg wk ⟨g, hg.1⟩ fn
    refine ⟨b, hb, (sat j b).mpr fun n hn => ?_⟩
    obtain_dep ⟨a, ha, na⟩ := range.2.2 n hn
    exact mono j n ((hk.1.mem hb).transitive a ha) ((read n a).mp (spec n a na))
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  obtain_dep ⟨A, club, closed⟩ := oc_fn_club_l I Z hw wk reg (fn0_of_function_l K fn)
  have ca : ClubIn A κ := by
    refine ⟨club.1.1, fun j hj => ?_, fun i hi ex co => ?_⟩
    · obtain_dep ⟨a, ha, ja⟩ := club.2 j hj
      exact ⟨a, club.1.1 a ha, ha, ja⟩
    · obtain ⟨j, hj⟩ := ex
      obtain_dep ⟨a, ha, ac, _⟩ := co j hj
      refine club.1.2 i hi ⟨⟨a, ha, ac⟩, fun k hk' => ?_⟩
      obtain_dep ⟨b, hb, bc, kb⟩ := co k hk'
      exact ⟨b, hb, kb, bc⟩
  refine ⟨A, ca, fun i hi => ⟨((closed i).mp hi).2.1, fun j hj n hn => ?_⟩⟩
  have cl := (closed i).mp hi
  obtain_dep ⟨b, _, jb⟩ := fn.2.2 j (hk.1.transitive i cl.1 j hj)
  exact mono j n ((hk.1.mem cl.1).transitive b (cl.2.2 j b hj jb))
    ((sat j b).mp (spec j b jb) n hn)

theorem sealDense (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (hp : Earlier M ω κ P) (code : M.IsSetInjectionFromTo I E P κ)
    (dia : DiamondSeq κ V D) (built : Built M ω E D F κ)
    (d : Dense M P F U) :
    ∃ i, M.mem i κ ∧ ∀ x, Lev M ω x i →
      ∃ y, M.mem y U ∧ Extends M F x y ∧ ∃ j, M.mem j i ∧ Lev M ω y j := by
  let ρ : Env M 2 := ⟨fun j => [E,U].get j, fun _ => E⟩
  let φ : UnarySchema 2 := {code := closedₛ marked_m (.bound 1) (.bound 2) .newest}
  obtain ⟨X, mem⟩ := ZF.separation_exists_d Z φ ρ κ
  have mark c : M.mem c X ↔ M.mem c κ ∧ Marked M E U c :=
    (mem c).trans (and_congr_right fun _ => readₛ marked_sat_l M C.1 ..)
  obtain_dep ⟨A, club, cover⟩ := witnessClub C hw hk hp code d
  obtain_dep ⟨i, t, ia, it, guess⟩ := dia.2.2 X A (fun c hc => ((mem c).mp hc).1) club
  have hi := club.1 i ia
  obtain_dep ⟨r, B, ir, hb, rule⟩ := built i hi
  obtain_dep ⟨lim, all⟩ := cover i ia
  have req : Required M E D F i B := by
    intro p pb
    obtain_dep ⟨j, hj, n, hn, pair⟩ := (hb p).mp pb
    obtain_dep ⟨x, xjn, y, hy, yx, h, hh, yh, c, hc, yc⟩ := all j hj n hn
    have eq := kpair_unique_l M C.1 xjn pair
    subst x
    have ct := (guess c).mpr ⟨(mark c).mpr ⟨hk.1.transitive i hi c hc, y, hy, yc⟩, hc⟩
    exact ⟨y, (hb y).mpr ⟨h, hh, yh⟩, yx, t, c, it, yc, ct⟩
  obtain ⟨j, hj⟩ := lim.2.1
  obtain_dep ⟨e, _, he⟩ := hw.1.1
  obtain ⟨p, pe⟩ := I.total j e
  have pb := (hb p).mpr ⟨j, hj, e, he, pe⟩
  refine ⟨i, hi, fun x xi => ?_⟩
  obtain ⟨n, hn, xn⟩ := xi
  obtain_dep ⟨a, na, path, _⟩ := rule.1 n hn
  obtain_dep ⟨y, ya, s, c, is', yc, cs⟩ := path.2.2.2.2 req ⟨p, pb⟩
  have eq := (fn0_function_l K dia.1).1.2 i s t is' it
  subst s
  obtain_dep ⟨z, hz, zc⟩ := ((mark c).mp ((guess c).mp cs).1).2
  have eq := code.2 z y c zc yc
  subst z
  exact ⟨y, hz, Or.inr ⟨i, n, r, a, xn, ir, na, ya⟩, (hb y).mp (path.1 y ya)⟩

end InfinitaryCombinatorics.Suslin
