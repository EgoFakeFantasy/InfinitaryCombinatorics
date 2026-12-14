import ReflectRow

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ γ F K D V b κ A C S a : M.Domain}

theorem self_restrict {x} (r : Row_d M a x) : M.IsRestrictionOf pairs x x a :=
  ⟨r.graph, fun i s => ⟨fun h => ⟨r.domain i s h, h⟩, And.right⟩⟩

theorem splice_below (link : Row_link_d pairs a C S D V) {p x q}
    (hp : M.mem p D) (rest : M.IsRestrictionOf pairs x p a)
    (hq : M.mem q C) (qx : Entry_d M q x S) : Cmp_d M D V D q p := by
  obtain_dep ⟨r, splice⟩ := row_splice_exists_l M zf a q p
  obtain ⟨hr, rp, rq⟩ := link.splice p x q r hp rest hq qx splice
  exact ⟨r, ⟨hr, fun eq => KP.mem_irrefl_d kp D (eq ▸ hr), rq⟩, rp⟩

/-- If p projects to x and q refines x, any earlier y compatible with q
is compatible with p. Project the common extension, then splice it back. -/
theorem splice_compatible (link : Row_link_d pairs a C S D V)
    (L : Cond_order_d M C S C) (O : Cond_order_d M D V D)
    {p x q y} (hp : M.mem p D) (hx : M.mem x C) (rest : M.IsRestrictionOf pairs x p a)
    (hq : M.mem q C) (qx : Entry_d M q x S) (hy : M.mem y C)
    (cmp : Cmp_d M D V D q y) : Cmp_d M D V D p y := by
  obtain_dep ⟨r, hr, ry⟩ := cmp
  obtain_dep ⟨u, hu, ru⟩ := link.restrict r hr.1
  have uq := link.mono r q u q hr.1 (link.mem q hq) ru
    (self_restrict Z (link.rows q hq)) hr.2.2
  have uy := link.mono r y u y hr.1 (link.mem y hy) ru
    (self_restrict Z (link.rows y hy)) ry
  obtain_dep ⟨v, hv, vp⟩ := splice_below Z link hp rest hu (L.trans u q x hu hq hx uq qx)
  exact ⟨v, ⟨hv.1, hv.2.1, vp⟩, O.trans v u y hv.1 (link.mem u hu) (link.mem y hy)
    hv.2.2 ((link.order u y hu hy).mpr uy)⟩

/-- An antichain is contained in a single proper prefix. -/
theorem antichain_cut (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F)
    (hw : M.IsOmega ω) (hωκ : M.mem ω κ) (reg : M.IsRegularCardinal pairs γ)
    (regκ : M.IsRegularCardinal pairs κ) (lt : M.mem κ γ)
    (den : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (anti : Antichain_d M D V D A) :
    ∃ a C S, M.mem a γ ∧ Entry_d M a C F ∧ Entry_d M a S K ∧ M.MemberSubset A C := by
  obtain_dep ⟨a, ha, tall, close⟩ := reflecting_cut Z hw hωκ reg regκ lt
    (fun _ hi => reflect_row Z sys supp reg (reg.1.1.transitive κ lt ω hωκ) lt den hd hv anti hi)
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd ha
  have link := sys.links a γ C S D V hc hs hd hv (reg.1.1.transitive.memberSubset ha)
  refine ⟨a, C, S, ha, hc, hs, ?_⟩
  intro p pa
  have hp := (anti.1 p pa).1
  obtain_dep ⟨x, hx, rest⟩ := link.restrict p hp
  obtain_dep ⟨α, B, hα, hb, xb⟩ := row_early Z sys supp tall.1.1 hc hs
    (Tall_d.bound Z tall) hx
  obtain_dep ⟨β, hβ, B', R, E, hb', hr, dense, reflect⟩ := close α hα
  have eq := sys.conditions.2.1.2 α B' B hb' hb
  subst B'
  obtain_dep ⟨q, qe, qx⟩ := dense x xb
  have small := sys.links α a B R C S hb hr hc hs (tall.1.1.transitive.memberSubset hα)
  have hq := small.mem q qx.1
  have le := (small.order q x qx.1 xb).mpr qx.2.2
  obtain_dep ⟨P, ip, y, ya, yp, cmp⟩ := reflect q qe ⟨p, pa, splice_below Z link hp rest hq le⟩
  obtain_dep ⟨T, ht⟩ := (sys.relations.2.2 β).mp ((sys.conditions.2.2 β).mpr ⟨P, ip⟩)
  have hy := (sys.links β a P T C S ip ht hc hs (tall.1.1.transitive.memberSubset hβ)).mem y yp
  have same := anti.2 p y pa ya (splice_compatible Z link (sys.stages a C S hc hs).order
    (sys.stages γ D V hd hv).order hp hx rest hq le hy cmp)
  exact same.symm ▸ hy

/-- The upstream chain condition is parameterized by a bound on the
size of antichains. With κ = ω₁ this is the ω₂-chain condition. -/
theorem prefix_chain (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F)
    (hw : M.IsOmega ω) (hωκ : M.mem ω κ) (reg : M.IsRegularCardinal pairs γ)
    (regκ : M.IsRegularCardinal pairs κ) (lt : M.mem κ γ)
    (den : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) : Ccc_d M pairs κ D V D := by
  intro A anti
  obtain_dep ⟨a, C, S, ha, hc, hs, sub⟩ := antichain_cut Z sys supp hw hωκ reg regκ lt den hd hv anti
  obtain_dep ⟨E, ec, ⟨f, ef⟩, dense⟩ := den a C S ha hc hs
  have link := sys.links a γ C S D V hc hs hd hv (reg.1.1.transitive.memberSubset ha)
  let ρ := (Definable.nilEnv S).push S
  let φ : BinarySchema 1 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have read p q : φ.denote ρ p q ↔ Entry_d M q p S :=
    readₛ entry_sat_l M Z.1 ((ρ.push p).push q) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨J, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := E) (by
    intro p hp
    obtain_dep ⟨q, qp, qe⟩ := dense p (sub p hp)
    exact ⟨q, qe, (read p q).mpr qp.2.2⟩)
  have inj : M.IsSetInjectionFromTo pairs J A E := by
    refine ⟨fn, ?_⟩
    intro p q x px qx
    have hp := fn.input_mem_of_pairMember px
    have hq := fn.input_mem_of_pairMember qx
    have hx := ec x (fn.output_mem_of_pairMember px)
    have xd := link.mem x hx
    exact anti.2 p q hp hq ⟨x, ⟨xd, fun e => KP.mem_irrefl_d kp D (e ▸ xd),
      (link.order x p hx (sub p hp)).mpr ((read p x).mp (law p x px))⟩,
      (link.order x q hx (sub q hq)).mpr ((read q x).mp (law q x qx))⟩
  exact ZF.exists_compositionInjection zf pairs inj ef

end InfinitaryCombinatorics.CountableSupport
