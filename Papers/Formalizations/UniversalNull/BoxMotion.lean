import Formalizations.UniversalNull.CellPass
import Formalizations.UniversalNull.TensorBook
import Formalizations.UniversalNull.TrackTail

/-! The same prefix permutation acts on all inputs. Each track may
see a different prefix length, in both directions. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable {Φ : M.Domain → M.Domain → M.Domain → Prop}
    (cover : ∀ c, M.mem c E → ∃ A B, Φ c A B)
    (pass : ∀ c A B, Φ c A B → M.mem c E ∧ CellPass_d pairs w P f A B)
    (src : ∀ u, M.mem u I ↔ M.mem u P ∧ ∀ c A B, Φ c A B → TrackIn_d M w P J c u A)
    (dst : ∀ u, M.mem u U ↔ M.mem u P ∧ ∀ c A B, Φ c A B → TrackIn_d M w P J c u B)

include hw py fe index cover pass src dst in
theoremₛ box_forward (fp : Pieces_d pairs w P X N f) (act : UnaryAction_d pairs w P f g)
    (ten : Tensor_d pairs w P E J g h) :
    (∀ u v, M.mem u I → ent u v h → M.mem v U) ∧ TailMap_d M w I h := by
  have go c A B (ok : Φ c A B) := pass_action Z hw py fp act (pass c A B ok).2
  have onCell {c A B} (ok : Φ c A B) {x y} (tr : OnTrack_d M w P J c I h x y) :
      M.mem x A ∧ ent x y g := by
    obtain_dep ⟨hx,hy,u,hu,v,uv,tx,ty⟩ := tr
    exact ⟨((src u).mp hu).2 c A B ok x hx tx,ten.2 u v uv c (pass c A B ok).1 x hx y hy tx ty⟩
  constructor
  · intro u v hu uv
    refine (dst v).mpr ⟨ten.1.output_mem_of_pairMember uv,?_⟩
    intro c A B ok y hy ty
    obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
    obtain ⟨xa,xy⟩ := onCell ok ⟨hx,hy,u,hu,v,uv,tx,ty⟩
    exact (go c A B ok).1 x y xa xy
  apply tail_by_track Z hw py fe index ten.1
  intro c hc n hn
  obtain_dep ⟨A,B,ok⟩ := cover c hc
  obtain_dep ⟨m,hm,lim⟩ := (go c A B ok).2 n hn
  refine ⟨m,hm,?_⟩
  intro x y u v tx ty eq
  obtain ⟨xa,xu⟩ := onCell ok tx
  obtain ⟨ya,yv⟩ := onCell ok ty
  exact lim x xa y ya eq u v xu yv

include hw py fe index cover pass src dst in
theoremₛ box_motion (fp : Pieces_d pairs w P X N f) (act : UnaryAction_d pairs w P f g)
    (one : Twin_d pairs w P g r) (ten : Tensor_d pairs w P E J g h)
    (many : Twin_d pairs w P h s) :
    Pre_d M P h U I ∧ TailMap_d M w I h ∧ TailMap_d M w U s := by
  obtain ⟨im,tail⟩ := box_forward Z hw py fe index cover pass src dst fp act ten
  obtain_dep ⟨g',gp,rev⟩ := reverse_pieces Z fp
  have op : UnaryAction_d pairs w P g' r := by
    refine ⟨one.2.1,?_⟩
    intro x y xy
    exact undo_move Z rev (act.2 y x ((one.2.2.1 y x).mpr xy))
  have inv : Tensor_d pairs w P E J r s := by
    refine ⟨many.2.1,?_⟩
    intro u v uv c hc x hx y hy tx ty
    exact (one.2.2.1 y x).mp (ten.2 v u ((many.2.2.1 v u).mpr uv) c hc y hy x hx ty tx)
  obtain ⟨back,tail'⟩ := box_forward Z hw py fe index (Φ := fun c B A => Φ c A B)
    (fun c hc => (cover c hc).elim fun A h => h.elim fun B ok => ⟨B,A,ok⟩)
    (fun c B A ok => ⟨(pass c A B ok).1,reverse_pass Z rev (pass c A B ok).2⟩)
    (fun u => (dst u).trans (and_congr Iff.rfl
      ⟨fun h c B A => h c A B,fun h c A B => h c B A⟩))
    (fun u => (src u).trans (and_congr Iff.rfl
      ⟨fun h c B A => h c A B,fun h c A B => h c B A⟩)) gp op inv
  refine ⟨?_,tail,tail'⟩
  intro u
  constructor
  · intro hu
    have hp := ((src u).mp hu).1
    obtain_dep ⟨v,_,uv⟩ := ten.1.2.2 u hp
    exact ⟨hp,v,im u v hu uv,uv⟩
  rintro ⟨_,v,hv,uv⟩
  exact back v u hv ((many.2.2.1 u v).mp uv)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
