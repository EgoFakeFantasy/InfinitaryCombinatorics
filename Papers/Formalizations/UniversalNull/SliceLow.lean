import Formalizations.UniversalNull.SlicePartition
import Formalizations.UniversalNull.MeshOrder

/-! If a conditioning event splits into two low-ratio pieces, it also
has low ratio. The second estimate controls a piece we discard entirely. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Forest
namespace Disintegration
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (positive : Samples.Positive_d pairs w A o H F)

include src dst emb pan in
theoremₛ split_slices (xx : ent X x L) (yy : ent Y y L) (aa : ent W a L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (add : BooleanZF.Join_d pairs B S X Y W)
    (dj : M.MemberSubset D J) (sx : Slice_d M F x D P)
    (sy : Slice_d M F y D Q) (sa : Slice_d M F a D T) :
    M.IsDisjoint P Q ∧ M.IsUnionOfTwo T P Q :=
  partition Z (finitary Z dst) pan (emb.function.output_mem_of_pairMember xx)
    (emb.function.output_mem_of_pairMember yy) (emb.meet _ _ _ _ _ _ xx yy emb.zero dis)
    (image_join Z src dst emb xx yy aa add) dj sx sy sa

include src dst emb pan tr ultra in
theoremₛ low_add (n : Mesh Z hw) (xx : ent X x L) (yy : ent Y y L) (aa : ent W a L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (add : BooleanZF.Join_d pairs B S X Y W)
    (lx : ¬ Often_d pairs H F n.val c x) (ly : ¬ Often_d pairs H F n.val c y) :
    ¬ Often_d pairs H F n.val c a := by
  rintro ⟨M₀,mh,high⟩
  obtain ⟨U,uh,bad⟩ := against Z ultra lx
  obtain ⟨V,vh,poor⟩ := against Z ultra ly
  obtain ⟨K,kh,ku,kv⟩ := ultra.1.2.2.2 _ _ uh vh
  obtain ⟨D,di,dk,dm⟩ := common_trial ultra kh mh
  obtain ⟨dj,fd,_⟩ := tr.1 _ di
  obtain ⟨P,sx⟩ := slice_exists Z F x D
  obtain ⟨Q,sy⟩ := slice_exists Z F y D
  obtain ⟨T,sa⟩ := slice_exists Z F a D
  obtain ⟨sep,un⟩ := split_slices Z src dst emb pan xx yy aa dis add dj sx sy sa
  have l := lt_of_not_ge (mt (ratio_iff Z (x := c) n fd sx).mpr (bad _ (ku _ dk)))
  have r := lt_of_not_ge (mt (ratio_iff Z (x := c) n fd sy).mpr (poor _ (kv _ dk)))
  have h := (ratio_iff Z n fd sa).mp (high _ dm)
  rw [size_add (slice_fin Z fd sx) (slice_fin Z fd sy) sep un _,
    votes_add Z hw F c (slice_fin Z fd sx) (slice_fin Z fd sy) _ sep un,mul_add] at h
  exact (add_lt_add l r).not_ge h

include pan in
theoremₛ meet_slice (hc : M.mem c A) (ha : M.mem a A) (meet : BooleanZF.Meet_d pairs A R c a d)
    (dj : M.MemberSubset D J) (sa : Slice_d M F a D T) (sd : Slice_d M F d D E) :
    Slice_d M F c T E := by
  intro j
  rw [sd j,sa j,and_assoc]
  refine and_congr_right fun jd => ?_
  obtain ⟨P,pw,ff,states⟩ := pan
  obtain ⟨U,_,ju⟩ := ff.2.2 _ (dj j jd)
  have vote := vote_at Z (A := A) (R := R) (o := o) (J := J) ⟨P,pw,ff,states⟩ ju
  rw [vote d,vote a,vote c]
  exact ((states j U ju).2.2.1 c hc a ha d meet).trans and_comm

theoremₛ infrequent (no : ¬ Frequent_d pairs H F n y)
    (maxi : FilterZF.Maximal_d (ℳ := M) I H) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ¬ Enough_d pairs F n y D := by
  obtainₛ P,pow := ⟪𝒫(I)⟫
  obtainₛ U,cut := ⟪D ∈ I | enough_sat_l(F,n,y,D)⟫ using pairs
  obtainₛ W,comp := ⟪D ∈ I | D ∉ U⟫
  have ui : M.MemberSubset U I := fun d h => ((cut d).mp h).1
  have wh := (FilterZF.maximal_decides_d kp pow maxi ui comp).resolve_left
    (fun h => no ⟨U,h,fun D hd => ((cut D).mp hd).2⟩)
  exact ⟨W,wh,fun D h r => ((comp D).mp h).2 ((cut D).mpr ⟨((comp D).mp h).1,r⟩)⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
