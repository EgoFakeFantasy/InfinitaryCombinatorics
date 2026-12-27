import Formalizations.MeetingMADNegativeGlobal.NativeTallImage
import YesMetaZFC.SetTheory.Ideal.CCCClub

namespace Formalizations.MeetingMADNegativeGlobal

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate ClubNext_d / clubNext_m (C α β) in M :=
  ⟪β ∈ C ∧ α ∈ β⟫

variable (M : Structure.{u}) in
set_predicate CoverBound_d / coverBound_m (K α β) in M :=
  ⟪∃ C, rd_entry0_sat_l(α,C,K) ∧ ∀ x ∈ C, x ∈ β⟫

variable {D V b : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- A forcing whose internal antichains have cardinality at most μ
pulls a final club on checked regular γ back to a ground club when
μ < γ. The ordinary ccc theorem would not suffice at μ = ω₁. -/
theorem cc_club_ground {ω μ γ : M.Domain}
    (hw : M.IsOmega ω) (wμ : M.mem ω μ) (lt : M.mem μ γ)
    (reg : M.IsRegularCardinal pairs γ)
    (O : Cond_order_d M D V D) (cc : Ccc_d M pairs μ D V D)
    (gen : Generic_d M D V D U) (hb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, (later).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e)
    (regE : (later).IsRegularCardinal (pairing ez) (e γ))
    {C' : (later).Domain} (club' : Oc_club_d (e γ) C') :
    ∃ C, Oc_club_d γ C ∧ (later).MemberSubset (e C) C' := by
  let ze := ZFC.models_zf_l ez
  have mem {x y} : (later).mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have wγ := reg.isCardinal.1.transitive μ lt ω wμ
  let ρ := (Definable.nilEnv C').push C'
  let φ : BinarySchema 1 := { code := closedₛ clubNext_m (.bound 2) (.bound 1) .newest }
  have read a c : φ.denote ρ a c ↔ ClubNext_d (later) C' a c :=
    readₛ clubNext_sat_l (later) ((ρ.push a).push c) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,flaw⟩ := zf_least_in_ordinal_l ze φ ρ
    (X := e γ) regE.isCardinal.1 (by
      intro a ha
      obtain_dep ⟨c,hc,ac⟩ := club'.2 a ha
      exact ⟨c,club'.1.1 c hc,(read a c).mpr ⟨hc,ac⟩⟩)
  obtain_dep ⟨P,K,power,kfn,cov⟩ := ccc_fn_cover_l O Z gen cc hb e inj full chk ff
  let η := (Definable.nilEnv K).push K
  let ψ : BinarySchema 1 := { code := closedₛ coverBound_m (.bound 2) (.bound 1) .newest }
  have readK a d : ψ.denote η a d ↔ CoverBound_d M K a d :=
    readₛ coverBound_sat_l M Z.1 ((η.push a).push d) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,gf,glaw⟩ := zf_least_in_ordinal_l zf ψ η
    (X := γ) reg.isCardinal.1 (by
      intro a ha
      obtain_dep ⟨Q,hQ,aQ⟩ := kfn.2.1 a ha
      have sub := (power Q).mp hQ
      obtain_dep ⟨d,hd,bound⟩ := regular_cut Z reg lt sub (cov a Q ha aQ).1
      exact ⟨d,hd,(readK a d).mpr ⟨Q,aQ,bound⟩⟩)
  obtain_dep ⟨C,cl,spec⟩ := oc_fn_club_l pairs zf hw wγ reg gf
  refine ⟨C,cl,?_⟩
  intro y hy
  obtain ⟨δ,hδ,rfl⟩ := (full C y).mp hy
  obtain ⟨hδγ,hlim,closed⟩ := (spec δ).mp hδ
  have step (x : (later).Domain) (hx : (later).mem x (e δ)) :
      ∃ q, (later).mem q (e δ) ∧ (later).mem x q ∧ (later).mem q C' := by
    obtain ⟨a,ha,rfl⟩ := (full δ x).mp hx
    have haγ := reg.isCardinal.1.transitive δ hδγ a ha
    obtain_dep ⟨q,hq,aq⟩ := ff.2.1 (e a) (mem.mpr haγ)
    have next := (read (e a) q).mp (flaw (e a) q aq).2.2
    obtain_dep ⟨d,hd,ad⟩ := gf.2.1 a haγ
    obtain_dep ⟨Q,aQ,bound⟩ := (readK a d).mp (glaw a d ad).2.2
    have hqd := (cov a Q haγ aQ).2 q aq
    obtain ⟨q₀,hq₀,rfl⟩ := (full Q q).mp hqd
    have dδ := closed a d ha ad
    have qδ := hlim.1.transitive d dδ q₀ (bound q₀ hq₀)
    exact ⟨e q₀,mem.mpr qδ,next.2,next.1⟩
  apply club'.1.2 (e δ) (mem.mpr hδγ)
  refine ⟨?_,step⟩
  obtain_dep ⟨a,ha⟩ := hlim.2.1
  obtain_dep ⟨q,hq,_,hqc⟩ := step (e a) (mem.mpr ha)
  exact ⟨q,hq,hqc⟩

end Formalizations.MeetingMADNegativeGlobal