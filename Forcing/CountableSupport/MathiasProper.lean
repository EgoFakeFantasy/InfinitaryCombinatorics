import MathiasSteps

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
set_predicate Pick_d / pick_m (F i m) in M :=
  ⟪i ∈ m ∧ ∃ p s a, entry_sat_l(i, p, F) ∧ kpair_sat_l(p, s, a) ∧ m ∈ a⟫

variable {ω A T top : M.Domain}

def Almost (M : Structure.{u}) (ω b a : M.Domain) : Prop :=
  ∃ n, M.mem n ω ∧ ∀ m, M.mem m b → M.mem n m → M.mem m a

/-- One point above its index in each reservoir suffices. The first
i+1 choices have an internal bound, even for nonstandard i. -/
theorem diagonal (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    {P F p s a} (fn : M.IsSetFunctionFromTo pairs F ω P) (pa : M.MemberSubset P A)
    (zero : ∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p F)
    (chain : ∀ i j x y, M.mem i j → Entry_d M i x F → Entry_d M j y F → Thin_d M x y)
    (ps : KPair_d M p s a) :
    ∃ b, M.MemberSubset b a ∧ (∀ i, M.mem i ω → ∃ m, M.mem m b ∧ M.mem i m) ∧
      ∀ i x t c, Entry_d M i x F → KPair_d M x t c → Almost M ω b c := by
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ pick_m (.bound 2) (.bound 1) .newest }
  have read i m : φ.denote ρ i m ↔ Pick_d M F i m :=
    readₛ pick_sat_l M Z.1 ((ρ.push i).push m) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, choose, picked⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := ω) (by
    intro i hi
    obtain_dep ⟨x, hx, ix⟩ := fn.2.2 i hi
    obtain_dep ⟨t, c, xt, pool⟩ := (pos.1 x).mp (pa x hx)
    obtain_dep ⟨m, hm, im⟩ := pool.2.2.2.1 i hi
    exact ⟨m, pool.2.1 m hm, (read i m).mpr ⟨im, x, t, c, ix, xt, hm⟩⟩)
  obtain_dep ⟨b, range⟩ := ZF.exists_range_of_setFunction zf pairs choose.1 choose.2.1
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  have ord := hw.isOrdinal kp
  refine ⟨b, ?_, ?_, ?_⟩
  · intro m hm
    obtain_dep ⟨i, im⟩ := (range m).mp hm
    obtain_dep ⟨_, x, t, c, ix, xt, mc⟩ := (read i m).mp (picked i m im)
    rcases ord.wellOrder.linear.compare o ho i (choose.input_mem_of_pairMember im) with eq | oi | io
    · have e := Z.1.eq_of_same_members o i eq
      subst i
      have ex := fn.1.2 o p x (zero o empty) ix
      subst x
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps xt
      exact mc
    · exact thin_sub (chain o i p x oi (zero o empty) ix) ps xt m mc
    · exact (empty i io).elim
  · intro i hi
    obtain_dep ⟨m, _, im⟩ := choose.2.2 i hi
    exact ⟨m, (range m).mpr ⟨i, im⟩, ((read i m).mp (picked i m im)).1⟩
  · intro i x t c ix xt
    have hi := fn.input_mem_of_pairMember ix
    obtain_dep ⟨n, hn, bound⟩ := ZF.omega_prefix_bound_l zf hw choose hi
    refine ⟨n, hn, fun m hm nm => ?_⟩
    obtain_dep ⟨j, jm⟩ := (range m).mp hm
    have bad (h : M.mem j i ∨ j = i) : False :=
      KP.mem_irrefl_d kp n ((ord.mem hn).transitive m (bound j m h jm) n nm)
    obtain_dep ⟨_, y, u, d, jy, yu, md⟩ := (read j m).mp (picked j m jm)
    rcases ord.wellOrder.linear.compare j (choose.input_mem_of_pairMember jm) i hi with eq | ji | ij
    · exact (bad (Or.inr (Z.1.eq_of_same_members j i eq))).elim
    · exact (bad (Or.inl ji)).elim
    · exact thin_sub (chain i j x y ij ix jy) xt yu m md

/-- Trim a reservoir into any set almost containing it. -/
theorem trim (hw : M.IsOmega ω) {s a c} (pool : StemPool_d pairs ω s a)
    (almost : Almost M ω a c) :
    ∃ b, StemPool_d pairs ω s b ∧ M.MemberSubset b a ∧ M.MemberSubset b c := by
  obtain_dep ⟨b, meet⟩ := KP.intersection_exists_d kp a c
  have sub : M.MemberSubset b a := fun m hm => ((meet m).mp hm).1
  refine ⟨b, ⟨pool.1, fun m hm => pool.2.1 m (sub m hm), pool.2.2.1, ?_,
    fun i hi j hj => pool.2.2.2.2 i hi j (sub j hj)⟩, sub, fun m hm => ((meet m).mp hm).2⟩
  obtain_dep ⟨n, hn, tail⟩ := almost
  intro i hi
  have ord := hw.isOrdinal kp
  have above : ∃ k, M.mem k ω ∧ ∀ m, M.mem m a → M.mem k m → M.mem i m ∧ M.mem n m := by
    rcases ord.wellOrder.linear.compare n hn i hi with eq | ni | inn
    · have e := Z.1.eq_of_same_members n i eq
      exact ⟨i, hi, fun _ _ h => ⟨h, e.symm ▸ h⟩⟩
    · exact ⟨i, hi, fun m hm im => ⟨im, (ord.mem (pool.2.1 m hm)).transitive i im n ni⟩⟩
    · exact ⟨n, hn, fun m hm nm => ⟨(ord.mem (pool.2.1 m hm)).transitive n nm i inn, nm⟩⟩
  obtain_dep ⟨k, hk, both⟩ := above
  obtain_dep ⟨m, hm, km⟩ := pool.2.2.2.1 k hk
  exact ⟨m, (meet m).mpr ⟨hm, tail m hm (both m hm km).2⟩, (both m hm km).1⟩

theorem master (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    {S N p} (space : Fseq_space_d pairs ω ω S) (small : M.CardinalLessOrEqual pairs S ω)
    (count : M.CardinalLessOrEqual pairs N ω) (closed : Closed (M := M) A S N)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ Mstr_d M A T A N q := by
  have nz x (hx : M.mem x A) : x ≠ A := fun eq => KP.mem_irrefl_d kp A (eq ▸ hx)
  have edge := pos.2.2.1
  have trans := (order_top Z hw pos).1.2
  obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨P, F, fn, pa, inN, zero, chain, slots⟩ :=
    schedule Z hw pos small count closed hp pn
  obtain_dep ⟨b, ba, ub, diag⟩ := diagonal Z hw pos fn pa zero chain ps
  obtain_dep ⟨q, qs⟩ := (pairs).total s b
  have hq := (pos.1 q).mpr ⟨s, b, qs, pool.1, fun i hi => pool.2.1 i (ba i hi),
    pool.2.2.1, ub, fun i hi j hj => pool.2.2.2.2 i hi j (ba j hj)⟩
  refine ⟨q, ⟨hq, nz q hq, (edge q p).mpr ⟨hq, hp, s, b, s, a, qs, ps,
    fun _ h => h, ba, fun _ h => Or.inl h⟩⟩, hq, nz q hq, ?_⟩
  intro D dn dense r hr
  -- First work below r without any restriction to N. Only the finite
  -- stem of this dense extension determines which slot to consult.
  obtain_dep ⟨d, dr, hd⟩ := dense.2 r hr.1 hr.2.1
  have dq := trans d r q dr.1 hr.1 hq dr.2.2 hr.2.2
  obtain_dep ⟨t, c, dt, dc⟩ := (pos.1 d).mp dr.1
  obtain_dep ⟨_, _, t', c', s', b', dt', qs', _, cb, _⟩ := (edge d q).mp dq
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M dt dt'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M qs qs'
  obtain_dep ⟨f, hf, list⟩ := stem_code Z hw space dc.1 dc.2.2.1
  obtain_dep ⟨i, j, x, y, ix, jy, answer⟩ := slots f D hf dn
  obtain_dep ⟨u, e, xu, _⟩ := (pos.1 x).mp (pa x (fn.output_mem_of_pairMember ix))
  have near k z v w (kz : Entry_d M k z F) (zv : KPair_d M z v w) : Almost M ω c w := by
    obtain_dep ⟨n, hn, cut⟩ := diag k z v w kz zv
    exact ⟨n, hn, fun m hm => cut m (cb m hm)⟩
  -- Trim into the input pool of the slot. This proves that a reply
  -- exists and therefore the chosen output y really gives one.
  obtain_dep ⟨l, tl, lc, le⟩ := trim Z hw dc (near i x u e ix xu)
  obtain_dep ⟨z, zt⟩ := (pairs).total t l
  have hz := (pos.1 z).mpr ⟨t, l, zt, tl⟩
  obtain_dep ⟨_, _, ⟨v, w, yv, list'⟩, hit⟩ := answer
    ⟨z, hz, ⟨u, e, t, l, xu, zt, le⟩, ⟨t, l, zt, list⟩, d, hd, t, l, c, zt, dt, lc⟩
  have vt := Z.1.eq_of_same_members v t (fun n => (list' n).trans (list n).symm)
  subst v
  obtain_dep ⟨d', dn', hd', t', w', g, yt, dg, wg⟩ := closed.2 D y dn
    (inN y (fn.output_mem_of_pairMember jy)) (fun h a => (dense.1 h a).1) hit
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M yv yt
  -- The output pool also almost contains c. Trimming again gives a
  -- common extension of d and the actual member d' of D ∩ N.
  obtain_dep ⟨h, th, hc, hw'⟩ := trim Z hw dc (near j y t w jy yv)
  obtain_dep ⟨m, mt⟩ := (pairs).total t h
  have hm := (pos.1 m).mpr ⟨t, h, mt, th⟩
  have md := (edge m d).mpr ⟨hm, dr.1, t, h, t, c, mt, dt, fun _ a => a,
    hc, fun _ a => Or.inl a⟩
  exact ⟨d', hd', dn', m, ⟨hm, nz m hm, trans m d r hm dr.1 hr.1 md dr.2.2⟩,
    (edge m d').mpr ⟨hm, (dense.1 d' hd').1, t, h, t, g, mt, dg, fun _ a => a,
      fun n a => wg n (hw' n a), fun _ a => Or.inl a⟩⟩

/-- Classical Mathias forcing with unrestricted infinite reservoirs. -/
theorem proper (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top) : Proper_d pairs ω A T A := by
  obtain_dep ⟨S, space, small⟩ := ZF.fseq_countable_space_l pairs zf hw (X := ω)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  intro X hX
  obtain_dep ⟨C, hc, closed⟩ := club Z hw small hX
  exact ⟨C, hc, fun N hn p pn hp _ =>
    master Z hw pos space small (hc.members N hn).2 (closed N hn) hp pn⟩

theorem presentation : Definable.Presentation.{u} formula := by
  refine ⟨description, ?_⟩
  intro N C η h
  obtain_dep ⟨w, hw, pos⟩ := (formula_iff C η).mp h
  obtain ⟨pre, greatest⟩ := order_top C hw pos
  exact ⟨pre, greatest, w, hw, proper C hw pos⟩

/-- Every row, including the last one, is proper at arbitrary internal length. -/
theorem proper_iteration {ω γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
        (Definable.nilEnv ω) δ F G ∧ Entry_d M γ D F ∧ Entry_d M γ V G ∧
      ∀ α B R, Entry_d M α B F → Entry_d M α R G → Proper_d pairs ω B R B := by
  obtain_dep ⟨δ, b, F, G, D, V, succ, it, hd, hv⟩ := iteration Z hw ord
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections (Definable.nilEnv ω))
  exact ⟨δ, b, F, G, D, V, succ, it, hd, hv, row_iteration_proper_l Z hw rule pr it⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
