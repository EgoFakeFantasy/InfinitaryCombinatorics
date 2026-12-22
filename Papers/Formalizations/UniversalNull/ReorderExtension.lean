import Formalizations.UniversalNull.ReindexExtension
import Formalizations.UniversalNull.LaneForest

/-! The two extensions of inverse prefix maps are again mutually inverse. Their action is read on old points. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion BooleanZF Support RandomInput Prefix
variable (sys : System_d pairs w P X T R b D V) (dense : DenseReals_d M w P Q)
    (points : ∀ k, M.mem k w → ∀ x, M.mem x Q →
      ∃ l, M.mem l w ∧ ∃ y, M.mem y Q ∧ Point_d M f k x l y)

include hw sys dense points in
theoremₛ dense_reindex_unique (hq : M.mem q D) (hr : M.mem r D)
    (pq : Reindexed_d M w Q f p q) (pr : Reindexed_d M w Q f p r) : q = r := by
  apply dense_agreement Z hw sys dense hq hr
  intro k hk x hx a
  obtain_dep ⟨l,hl,y,hy,xy⟩ := points k hk x hx
  exact (pq k hk x hx l hl y hy xy a).trans (pr k hk x hx l hl y hy xy a).symm

include hw sys dense points in
theoremₛ dense_reindex_mono (hr : M.mem r D) (hs : M.mem s D)
    (pr : Reindexed_d M w Q f p r) (qs : Reindexed_d M w Q f q s)
    (pq : ent p q V) : ent r s V := by
  apply dense_refine Z hw sys dense hr hs
  intro k hk x hx a c ax cx
  obtain_dep ⟨l,hl,y,hy,xy⟩ := points k hk x hx
  exact ((sys.2.2 p q).mp pq).2.2 l hl y (dense.1 _ hy) a c
    ((pr k hk x hx l hl y hy xy a).mp ax) ((qs k hk x hx l hl y hy xy c).mp cx)

include hw sys dense points in
theoremₛ dense_motion
    (pre : ∀ k, M.mem k w → ∀ x, M.mem x Q →
      ∃ l, M.mem l w ∧ ∃ y, M.mem y Q ∧ Point_d M h k x l y)
    (reverse : ∀ p q, Reindexed_d M w Q f p q ↔ Reindexed_d M w Q h q p)
    (fw : ∀ p, M.mem p D → ∃ q, M.mem q D ∧ Reindexed_d M w Q f p q)
    (bw : ∀ q, M.mem q D → ∃ p, M.mem p D ∧ Reindexed_d M w Q h q p) :
    ∃ g, Reorders_d M w Q D V f g := by
  obtainₛ g,fn,graph := ⟪p ∈ D ↦ q ∈ D | q ∈ D ∧ Prefix.reindexed_sat_l(w,Q,f,p,q)⟫ using pairs
  case unique => exact fun _ _ _ _ a c => dense_reindex_unique Z hw sys dense points a.1 c.1 a.2 c.2
  have bij : M.IsSetBijectionFromTo pairs g D D := by
    refine ⟨⟨fn,?_⟩,?_⟩
    · intro p q r pr qr
      obtain ⟨hp,_,a⟩ := (graph p r).mp pr
      obtain ⟨hq,_,c⟩ := (graph q r).mp qr
      exact dense_reindex_unique Z hw sys dense pre hp hq ((reverse p r).mp a) ((reverse q r).mp c)
    intro q hq
    obtain_dep ⟨p,hp,qp⟩ := bw q hq
    exact ⟨p,hp,(graph p q).mpr ⟨hp,hq,(reverse p q).mpr qp⟩⟩
  refine ⟨g,aut_of_bij_l Z.1 (KP.exists_pair kp) bij ?_ ?_,graph⟩
  · intro p q r s pr qs
    obtain ⟨hp,hr,a⟩ := (graph p r).mp pr
    obtain ⟨hq,hs,c⟩ := (graph q s).mp qs
    exact ⟨dense_reindex_mono Z hw sys dense points hr hs a c,
      dense_reindex_mono Z hw sys dense pre hp hq ((reverse p r).mp a) ((reverse q s).mp c)⟩
  intro p q pq
  exact ⟨fun e => (KP.mem_irrefl_d kp D (e ▸ fn.input_mem_of_pairMember pq)).elim,
    fun e => (KP.mem_irrefl_d kp D (e ▸ fn.output_mem_of_pairMember pq)).elim⟩

section
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
variable {l' k' x' y' P' X' T' R' b' D' V' p' q' : N₀.Domain}
    (prodX : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (fp : Pieces_d pairs w P X N f)
    (py' : N₀.IsPowerSetOf P' (ι w))
    (sys₁ : System_d tar (ι w) P' X' T' R' b' D' V')

include hw py Z' inj all prodX hN fp py' sys₁ in
theoremₛ reorder_in_extension :
    ∃ g, Reorders_d N₀ (ι w) (ι P) D' V' (ι f) g := by
  obtain_dep ⟨h,inv,back⟩ := reverse_pieces Z fp
  have law := checked_law Z Z' ι inj all hw py
  refine dense_motion Z' law.1 sys₁ (law.2 P' py').1
    (fun _ hk _ hx => points_in_extension Z Z' ι inj all prodX fp hk hx)
    (fun _ hk _ hx => points_in_extension Z Z' ι inj all prodX inv hk hx) ?_
    (fun _ => reindex_in_extension Z hw py Z' ι inj all prodX hN fp py' sys₁)
    (fun _ => reindex_in_extension Z hw py Z' ι inj all prodX hN inv py' sys₁)
  have rev k x l y : Point_d N₀ (ι h) k x l y ↔ Point_d N₀ (ι f) l y k x := by
    constructor
    · intro xy
      obtain_dep ⟨_,_,_,_,a,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all xy
      exact (image_piece_point Z Z' ι inj all).mpr ((back _ _ _ _).mp a)
    intro yx
    obtain_dep ⟨_,_,_,_,a,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all yx
    exact (image_piece_point Z Z' ι inj all).mpr ((back _ _ _ _).mpr a)
  exact fun p q =>
    ⟨fun r k hk x hx l hl y hy xy a => (r l hl y hy k hk x hx ((rev k x l y).mp xy) a).symm,
     fun r k hk x hx l hl y hy xy a => (r l hl y hy k hk x hx ((rev l y k x).mpr xy) a).symm⟩
end

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
