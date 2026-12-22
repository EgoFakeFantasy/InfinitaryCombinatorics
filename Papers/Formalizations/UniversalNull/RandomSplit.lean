import Formalizations.UniversalNull.RandomEvent

/-! A positive condition below a covered tree admits a refinement in a
single piece. Only the decision depth is transported across models. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal


variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
include inj all

theoremₛ check_decided (dec : Decided_d M P X n) :
    Decided_d N₀ (ι P) (ι X) (ι n) := by
  have mem {x y} : N₀.mem (ι x) (ι y) ↔ M.mem x y := image_member_l ι inj all
  intro x hx y hy eq
  obtain_dep ⟨a,ha,rfl⟩ := (all X x).mp hx
  obtain_dep ⟨b,hb,rfl⟩ := (all P y).mp hy
  exact mem.mpr (dec a ha b hb (fun i hi =>
    mem.symm.trans ((eq (ι i) (mem.mpr hi)).trans mem)))

include Z Z' in
theoremₛ pick_piece (hw : M.IsOmega w) (py : pow P w) (hn : M.mem n w)
    (cover : ∀ a, M.mem a U → ∃ X, M.mem X I ∧ M.mem a X)
    (dec : ∀ X, M.mem X I → Decided_d M P X n)
    {P' A' T' r' : N₀.Domain} (factor' : Factor_d (pairing Z') T' A' P')
    (hr : N₀.mem r' A') (tree : ∀ x, N₀.mem x r' → InTree_d N₀ (ι w) (ι U) x) :
    ∃ X, M.mem X I ∧ ∃ v, Entry_d N₀ v r' T' ∧ InsideTree_d N₀ A' (ι w) (ι X) v := by
  have law := checked_law Z Z' ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := factor'
  have eq := Z'.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  have power := random.2.1.1
  have nat := law.1
  have ni := (image_member_l ι inj all).mpr hn
  obtain ⟨mr,nr⟩ := (random.1 r').mp hr
  obtain_dep ⟨L,v,cl,meet,pos,fixed⟩ := Guardrail.Random.fixed_prefix Z' nat power ni mr.1 nr
  have hv := (random.1 v).mpr ⟨measurable_inter Z' nat power mr
    (meas_open Z' nat power (open_of_clopen cl)) meet,pos⟩
  have sub : N₀.MemberSubset v r' := fun x h => ((meet x).mp h).1
  have member : ∃ x, N₀.mem x v := by
    apply Classical.byContradiction
    intro none
    exact pos (CantorMass.singleton Z' nat power ((power (ι w)).mpr (fun _ h => h))
      (fun x h => (none ⟨x,h⟩).elim))
  obtain_dep ⟨x,hx⟩ := member
  obtain_dep ⟨a,ha,xa⟩ := tree x (sub x hx) (ι n) ni
  obtain_dep ⟨y,hy,rfl⟩ := (all U a).mp ha
  obtain_dep ⟨X,hi,yx⟩ := cover y hy
  refine ⟨X,hi,v,(random.2.1.2.2.2.1 v hv r' hr).mpr sub,hv,?_⟩
  have dense := (law.2 P' power).1
  obtain_dep ⟨Y,exp⟩ := expand Z' (ι w) P' (ι X)
  intro b hb
  have bp := mr.1 b (sub b hb)
  have hit := (expand_at Z' nat dense exp ni (check_decided ι inj all (dec X hi)) bp).mpr
    ⟨ι y,(image_member_l ι inj all).mpr yx,link (fixed b hb x hx) xa⟩
  exact ((exp b).mp hit).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
