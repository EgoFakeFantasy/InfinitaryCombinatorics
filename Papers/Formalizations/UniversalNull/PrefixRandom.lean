import Formalizations.UniversalNull.PrefixPartition
import Formalizations.UniversalNull.RandomCompletion

/-! Interpret the finite partitions in the full random completion.
A countable-union estimate proves the least-upper-bound property on
actual representatives, with no pointwise inference from a null quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate BoxVal_d / boxVal_m (w P D C J o e m E U) in M using K₀ :=
  ⟪∃ Y, event_sat_l(P,C,J,o,e,m,E,Y) ∧ represents_sat_l(w,P,D,Y,U)⟫

theoremₛ event_value (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D V)
    (reg : Regular_d M D V A S z) (fin : Finite_d pairs w C) (grid : Bits_d M w C J o e)
    (hN : M.mem N w) (lay : Layout_d M P n N C) (hm : M.mem m w)
    (fn : M.IsSetFunctionFromTo pairs E C P) :
    ∃ U, M.mem U A ∧ U ≠ z ∧ BoxVal_d pairs w P D C J o e m E U := by
  obtain_dep ⟨Y,ev⟩ := event Z P C J o e m E
  have cl := event_clopen Z hw fin grid hN lay hm ev
  have pos := event_positive Z hw power cl (event_nonempty Z hw power grid hN lay hm fn ev)
  have my := meas_open Z hw power (open_of_clopen cl)
  obtainₛ U,cut := ⟪x ∈ D | CantorMass.almost_sat_l(w,P,x,Y)⟫ using pairs
  have op := represents_open Z hw random my cut
  have yu := (cut Y).mpr ⟨(random.1 Y).mpr ⟨my,pos⟩,almost_incl Z hw P (fun _ h => h)⟩
  exact ⟨U,(reg.1 U).mpr op,fun eq => reg.2.1 Y (eq ▸ yu),Y,ev,cut⟩

include Z in
theoremₛ same_event (x : Event_d M P C J o e m E X) (y : Event_d M P C J o e m E Y) :
    X = Y := Z.1.eq_of_same_members X Y (fun v => (x v).trans (y v).symm)

theoremₛ value_join (hw : M.IsOmega w) (power : pow P w) (random : Full_d pairs w P D V)
    (reg : Regular_d M D V A S z) (fin : Finite_d pairs w C) (grid : Bits_d M w C J o e)
    (hN : M.mem N w) (lay : Layout_d M P n N C) (ha : M.mem a w)
    (fn : M.IsSetFunctionFromTo pairs I C P) (hu : M.mem U A)
    (box : BoxVal_d pairs w P D C J o e a I U) (hm : M.mem m w) (am : M.MemberSubset a m)
    (hb : M.mem b A)
    (upper : ∀ E, Pattern_d pairs P C I a m E → ∀ v, M.mem v A →
      BoxVal_d pairs w P D C J o e m E v → ent v b S) : ent U b S := by
  obtain_dep ⟨L,fl,pat⟩ := patterns Z hw hm fin P I a
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,ff,graph := ⟪E ∈ L ↦ Y ∈ Q | event_sat_l(P,C,J,o,e,m,E,Y)⟫ using pairs
  case total => exact fun E _ => event Z P C J o e m E
  case unique => exact fun _ _ _ _ => same_event Z
  case bound => exact fun _ Y _ ev => (pq Y).mpr (fun x h => ((ev x).mp h).1)
  obtainₛ K,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨i,hi,le⟩ := fl
  have count := CantorMass.trans Z (family_size Z ff ran) (CantorMass.trans Z le
    (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset hi)))
  obtain_dep ⟨X,ev,xu⟩ := box
  have mx := meas_open Z hw power (open_of_clopen (event_clopen Z hw fin grid hN lay ha ev))
  have un : M.IsUnionOf X K := by
    intro x
    constructor
    · intro hx
      obtain ⟨xp,rd⟩ := (ev x).mp hx
      obtain_dep ⟨E,hE,read⟩ := refine_point Z hw power grid lay hm am fn rd
      obtain_dep ⟨Y,_,ey⟩ := ff.2.2 E ((pat E).mpr hE)
      exact ⟨Y,(ran Y).mpr ⟨E,ey⟩,(((graph E Y).mp ey).2 x).mpr ⟨xp,read⟩⟩
    rintro ⟨Y,hy,xy⟩
    obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
    obtain ⟨he,ev'⟩ := (graph E Y).mp ey
    exact event_sub Z am ev ev' ((pat E).mp he).1 x xy
  obtain_dep ⟨B,_,bb⟩ := open_represents Z hw random ((reg.1 b).mp hb)
  refine (reg.2.2 U b).mpr ⟨hu,hb,(represents_order Z hw random mx xu bb).mpr ?_⟩
  apply almost_union Z hw power count _ un
  · intro Y hy
    obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
    obtain ⟨he,ev'⟩ := (graph E Y).mp ey
    have hE := (pat E).mp he
    obtain_dep ⟨v,hv,_,Y',ev'',yv⟩ := event_value Z hw power random reg fin grid hN lay hm hE.1.1
    have eq := same_event Z ev' ev''
    subst Y'
    have vb := upper E hE v hv ⟨Y,ev',yv⟩
    have my := meas_open Z hw power (open_of_clopen (event_clopen Z hw fin grid hN lay hm ev'))
    exact (represents_order Z hw random my yv bb).mp ((reg.2.2 v b).mp vb).2.2
  intro Y hy
  obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
  exact (pq Y).mp (ff.output_mem_of_pairMember ey)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
