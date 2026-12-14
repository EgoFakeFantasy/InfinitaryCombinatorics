import MillerBounds
import MillerSplitter

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable {G : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A G

/-- Every old unbounded family remains unbounded. No CH assumption
or external enumeration of the model is used. -/
theorem preserve_unbounded (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {B} (unb : UnboundedFamily pairs ω B) :
    UnboundedFamily (pairing ez) (e ω) (e B) := by
  obtain ⟨pre, top⟩ := order_top Z hw pos
  have O : Cond_order_d M A T A := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d kp A ((pos.2.2.2 p A).mp pa).2.1).elim⟩
  constructor
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := (full B f).mp hf
    exact image_function_l e inj full (unb.1 g hg)
  intro f hf
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨H, read⟩ := read_table Z O gen top.1 e checks W f
  let η := ((((Definable.nilEnv H).push ω).push A).push H).push B
  let φ : UnarySchema 4 := {
    code := closedₛ wins_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law q : φ.denote η q ↔ Wins_d M ω A H B q :=
    readₛ wins_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q, gq, good⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q, hq, qp, h⟩ := win Z hw pos hp H unb
    exact ⟨q, hq, (pos.2.2.2 q p).mpr ⟨hq, hp, qp⟩, (law q).mpr h⟩)
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj full
  rcases (law q).mp good with ⟨i, hi, no⟩ | ⟨g, gb, dense⟩
  · obtain_dep ⟨y, hy, iy⟩ := hf.2.2 _ (mem.mpr hi)
    obtain ⟨v, hv, rfl⟩ := (full ω y).mp hy
    obtain_dep ⟨a, pair⟩ := (pairs).total i v
    have aw := (prod a).mpr ⟨i, hi, v, hv, pair⟩
    obtain_dep ⟨b, bp, bf⟩ := iy
    have eq := kpair_unique_l (later) ez.1 (image_kpair_l e full pair) bp
    obtain_dep ⟨p, gp, ap⟩ := (read a aw).mp (eq.symm ▸ bf)
    obtain_dep ⟨r, gr, rq, rp⟩ := gen.directed q p gq gp
    exact (no ⟨r, (gen.proper r gr).1, ((pos.2.2.2 r q).mp rq).2.2,
      v, hv, a, pair, p, (gen.proper p gp).1, ((pos.2.2.2 r p).mp rp).2.2, ap⟩).elim
  refine ⟨e g, mem.mpr gb, ?_⟩
  rintro ⟨j, hj, bound⟩
  obtain ⟨k, hk, rfl⟩ := (full ω j).mp hj
  let ρ := (((((Definable.nilEnv H).push ω).push A).push H).push g).push k
  let ψ : UnarySchema 5 := {
    code := closedₛ ahead_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have ahead Q : ψ.denote ρ Q ↔ Ahead_d M ω A H g k Q :=
    readₛ ahead_sat_l M Z.1 (ρ.push Q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d zf ψ ρ A
  obtain_dep ⟨Q, gQ, qd⟩ := gen.meets q gq D (by
    intro r hr
    obtain_dep ⟨P, hp, pr, h⟩ := dense k hk r hr.1 ((pos.2.2.2 r q).mp hr.2.2).2.2
    exact ⟨P, ⟨hp, fun e => KP.mem_irrefl_d kp A (e ▸ hp),
      (pos.2.2.2 P r).mpr ⟨hp, hr.1, pr⟩⟩, (hd P).mpr ⟨hp, (ahead P).mpr h⟩⟩)
  obtain_dep ⟨i, hi, ki, v, u, iu, vu, a, pair, P, hp, qp, ap⟩ :=
    (ahead Q).mp ((hd Q).mp qd).2
  have hu := (unb.1 g gb).output_mem_of_pairMember iu
  have ord := hw.isOrdinal kp
  have aw := (prod a).mpr ⟨i, hi, v, ord.transitive u hu v vu, pair⟩
  have gp := gen.upward Q P gQ hp ((pos.2.2.2 Q P).mpr ⟨(gen.proper Q gQ).1, hp, qp⟩)
  have af := (read a aw).mpr ⟨P, gp, ap⟩
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  rcases bound _ (mem.mpr hi) (mem.mpr ki) _ _ ((edge i u g).mp iu)
      ⟨e a, image_kpair_l e full pair, af⟩ with eq | uv
  · exact KP.mem_irrefl_d kp v ((inj eq) ▸ vu)
  · exact KP.mem_irrefl_d kp u ((ord.mem hu).transitive v vu u (mem.mp uv))

/-- The same quotient witnesses both minima. The old graphs of functions
and the old subsets of ω are counted by injections from the ground. -/
theorem omega_one_bs (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {κ P} (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M S a s → Qval_d M A T A G s (e a)) ∧
      (later).IsOmega (e ω) ∧ (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
      LeastSize (pairing ez) (e κ) (UnboundedFamily (pairing ez) (e ω)) ∧
      LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, _, split⟩ := split_data Z hw pos gen one power ch
  obtain_dep ⟨B, space⟩ := ZF.exists_functionSpace zf pairs ω ω
  obtain_dep ⟨f, hf⟩ := function_space_bound Z hw power space
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨i, hi⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  have ub : UnboundedFamily pairs ω B := by
    refine ⟨fun x => (space x).mp, fun h hh => ?_⟩
    obtain_dep ⟨o, _, ho⟩ := hw.1.1
    have big : InfiniteReal_d M ω ω := by
      refine ⟨fun _ h => h, fun n hn => ?_⟩
      obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
      exact ⟨m, hm, succ.predecessor_mem⟩
    obtain_dep ⟨u, fu, up⟩ := later_point Z big
    obtain_dep ⟨l, fl, comp⟩ := ZF.exists_compositionFunction zf pairs hh fu
    refine ⟨l, (space l).mpr fl, Strict_d.not_ge Z hw hh fl ⟨o, ho, ?_⟩⟩
    intro n _ _ x y nx ny
    obtain_dep ⟨_, a, na, ay⟩ := (comp n y).mp ny
    exact (hh.1.2 n a x na nx) ▸ (up a y ay).1
  refine ⟨ez, e, chk, nat, first, ⟨first.isCardinal (ZFC.models_zf_l ez) (pairing ez),
    ⟨e B, ⟨e i, image_injection_l e inj full hi⟩, preserve_unbounded Z hw pos gen ez e chk full inj ub⟩,
    ?_⟩, split⟩
  intro μ lt X size unbounded
  obtain_dep ⟨h, fh, bound⟩ := countable_bounds ez nat first μ X lt size unbounded.1
  obtain_dep ⟨x, hx, no⟩ := unbounded.2 h fh
  exact no (Strict_d.le (bound x hx))

end Miller

end InfinitaryCombinatorics.CountableSupport
