import ReflectRow
import TraceReflection
import YesMetaZFC.SetTheory.Ideal.CCCClub

namespace Formalizations.MeetingMADNegativeGlobal

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate AboveIndex_d / aboveIndex_m (F y i) in M :=
  ⟪∃ t, entry_sat_l(i,t,F) ∧ y ∈ t⟫

/-- Ground cofinality κ remains enough for boundedness of all final
countable sequences at its checked ordinal, when checked κ is regular.
The sequence to be bounded is arbitrary in N, not assumed ground. -/
theorem tall_image {N : Structure.{u}} (z : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω κ α : M.Domain}
    (nat : N.IsOmega (e ω)) (lt : N.mem (e ω) (e κ))
    (reg : N.IsRegularCardinal (pairing z) (e κ))
    (cof : M.IsCofinality pairs κ α) : Tall_d (pairing z) (e ω) (e α) := by
  let ze := ZFC.models_zf_l z
  let ke := ZF.modelsKP ze
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) z.1
  obtain_dep ⟨f,seq⟩ := cof.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  have limE := (image_limit_kp_iff_l e inj full kp ke).mp lim
  let s := seq.2.1.1.1
  have fn : M.IsSetFunctionFromTo pairs f κ α := by
    refine ⟨s.2.1,s.2.2,?_⟩
    intro i hi
    obtain_dep ⟨a,ia⟩ := (s.2.2 i).mp hi
    exact ⟨a,seq.2.2.2 i hi a ia,ia⟩
  have fe : N.IsSetFunctionFromTo (pairing z) (e f) (e κ) (e α) :=
    image_function_l e inj full fn
  obtain_dep ⟨R,ran,sup⟩ := seq.2.2.1.2.2
  have above (y : N.Domain) (hy : N.mem y (e α)) :
      ∃ i, N.mem i (e κ) ∧ AboveIndex_d N (e f) y i := by
    obtain ⟨y₀,hy₀,rfl⟩ := (full α y).mp hy
    obtain_dep ⟨a,ha,ya⟩ := (sup y₀).mp hy₀
    obtain_dep ⟨i,ia⟩ := (ran a).mp ha
    exact ⟨e i,mem.mpr (fn.input_mem_of_pairMember ia),e a,(edge i a f).mp ia,mem.mpr ya⟩
  refine ⟨limE,?_⟩
  intro g hg
  obtain_dep ⟨Y,rg⟩ := ZF.exists_range_of_setFunction ze (pairing z) hg.1 hg.2.1
  have sub : N.MemberSubset Y (e α) := fun y hy =>
    ((rg y).mp hy).elim (fun _ iy => hg.output_mem_of_pairMember iy)
  have ordω := nat.isOrdinal ke
  have leω : N.CardinalLessOrEqual (pairing z) (e ω) (e ω) :=
    ZF.exists_inclusionInjection ze (pairing z) (fun _ h => h)
  have smallY := small_range z ordω leω hg.1 hg.2.1 rg
  let ρ := (Definable.nilEnv (e f)).push (e f)
  let φ : BinarySchema 1 := { code := closedₛ aboveIndex_m (.bound 2) (.bound 1) .newest }
  have read y i : φ.denote ρ y i ↔ AboveIndex_d N (e f) y i :=
    readₛ aboveIndex_sat_l N z.1 ((ρ.push y).push i) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,hh,law⟩ := ZFC.uniformize_formula_l (pairing z) z φ ρ (X := Y) (Y := e κ) (by
    intro y hy
    obtain_dep ⟨i,hi,yi⟩ := above y (sub y hy)
    exact ⟨i,hi,(read y i).mpr yi⟩)
  obtain_dep ⟨D,rd⟩ := ZF.exists_range_of_setFunction ze (pairing z) hh.1 hh.2.1
  have subD : N.MemberSubset D (e κ) := fun i hi =>
    ((rd i).mp hi).elim (fun _ yi => hh.output_mem_of_pairMember yi)
  have smallD := small_range z ordω smallY hh.1 hh.2.1 rd
  obtain_dep ⟨β,hβ,cut⟩ := regular_cut z reg lt subD smallD
  obtain ⟨b,hb,rfl⟩ := (full κ β).mp hβ
  obtain_dep ⟨a,ha,ba⟩ := fn.2.2 b hb
  refine ⟨e a,mem.mpr ha,?_⟩
  intro n y ny
  have hy := (rg y).mpr ⟨n,ny⟩
  obtain_dep ⟨j,hj,yj⟩ := hh.2.2 y hy
  have jb := cut j ((rd j).mpr ⟨y,yj⟩)
  obtain ⟨j₀,hj₀,rfl⟩ := (full κ j).mp hj
  obtain_dep ⟨v,jv,yv⟩ := (read y (e j₀)).mp (law y (e j₀) yj)
  obtain ⟨v₀,hv₀,rfl⟩ := (full α v).mp (fe.output_mem_of_pairMember jv)
  have va : M.mem v₀ a :=
    seq.2.1.2 j₀ hj₀ b hb (mem.mp jb) v₀ a ((edge j₀ v₀ f).mpr jv) ba
  exact (limE.1.mem (mem.mpr ha)).transitive (e v₀) (mem.mpr va) y yv

end Formalizations.MeetingMADNegativeGlobal