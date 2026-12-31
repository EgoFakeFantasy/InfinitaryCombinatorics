import Formalizations.UniversalNull.RandomTest
import Formalizations.UniversalNull.ChartPersistence
import Formalizations.UniversalNull.CheckedPrefix

/-! Forcing a later test while keeping the graph and the prescribed key
fixed. The input condition can be imposed on the entire random algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open RandomInput Guardrail.Prediction

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Passes_d / passes_m (G w k A f) bound in M using I₀ :=
  ⟪∃ P g, Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isFunctionFromTo_iff(g,P,P) ∧ extends_sat_l(w,P,f,g) ∧
    RandomInput.uniform_sat_l(w,g) ∧ separates_sat_l(w,g) ∧ chart_sat_l(w,P,P,g) ∧
    (∃ y ∈ P, ∀ Y ∈ G, inTree_sat_l(w,Y,y)) ∧
    ∀ y ∈ P, (∀ Y ∈ G, inTree_sat_l(w,Y,y)) →
      ∃ x ∈ P, unary_sat_l(w,k,x,y) ∧ inTree_sat_l(w,A,x) ∧
        ∃ t ∈ P, entry_sat_l(x,t,g)⟫

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include Z Z' inj all hw

theoremₛ enter_test (random : Full_d pairs w P D V)
    (ff : fn f P P) (uni : RandomInput.Uniform_d M w f) (sep : Separates_d M w f)
    (hn : M.mem n w) (sn : M.SuccessorOf n k) (slice : Slice_d pairs w P n k A B)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω) (gb : Ω B)
    {G' : N₀.Domain} (read : ∀ y, N₀.mem y G' ↔ ∃ p, Ω p ∧ ι p = y) :
    Passes_d (pairing Z') G' (ι w) (ι k) (ι A) (ι f) := by
  have power := random.2.1.1
  have law := checked_law Z Z' ι inj all hw power
  obtain_dep ⟨P',py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l Z') (ι w)
  obtain_dep ⟨g,gg,ext,ug,sg,chart⟩ :=
    Forest.persistent_chart Z Z' ι inj all hw power py' ff uni sep
  refine ⟨P',g,py',gg,ext,ug,sg,chart,?_,?_⟩
  · have sub : N₀.MemberSubset G' (ι D) := by
      intro y hy
      obtain_dep ⟨p,gp,rfl⟩ := (read y).mp hy
      exact (mem).mpr (gen.proper p gp).1
    have eq : (fun p => N₀.mem (ι p) G') = Ω := by
      funext p
      apply propext
      exact (read _).trans ⟨fun ⟨_,h,j⟩ => inj j ▸ h,fun h => ⟨p,h,rfl⟩⟩
    obtain_dep ⟨E,alpha⟩ := RandomCode.alphabet Z hw
    obtain_dep ⟨y,sy,hit,_⟩ := read_full Z hw random Z' ι inj all alpha sub (eq.symm ▸ gen)
    refine ⟨y,(py' y).mpr sy,?_⟩
    intro Y hY l hl
    obtain_dep ⟨U,_,rfl⟩ := (read Y).mp hY
    obtain_dep ⟨m,hm,rfl⟩ := (all w l).mp hl
    obtain_dep ⟨v,vu,yv⟩ := hit U hY m hm
    exact ⟨ι v,(mem).mpr vu,yv⟩
  intro y _ allY
  have tree := allY (ι B) ((read _).mpr ⟨B,gb,rfl⟩)
  obtain_dep ⟨x,hx,atc,xa⟩ := slice_tree Z' law.1 py' (a := ι k) (A := ι A)
    ((mem).mpr hn) (by
      intro v hv
      obtain_dep ⟨z,hz,rfl⟩ := (all B v).mp hv
      obtain_dep ⟨_,t,ht,tz⟩ := (slice z).mp hz
      exact ⟨ι t,(mem).mpr ht,check_attach Z Z' ι inj all hw hn tz⟩) tree
  exact ⟨x,hx,⟨ι n,(mem).mpr hn,(image_successor_iff_l kp Z'.1 ι inj all).mp sn,atc⟩,
    xa,gg.2.2 x hx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
