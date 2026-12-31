import Formalizations.UniversalNull.OldMajority
import Formalizations.UniversalNull.SideJoin
import Formalizations.UniversalNull.BoxPartition

/-! Positive and negative anchors for the fixed algebra. Evaluate an
arbitrary section in a generic extension and return to a decision on
one old box. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "leB" => Below_d M B R B
variable {A' T' P' s' t' u' v' : (Ext).Domain}
   (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
   (vp : Qval_d M B R B Ω t P')
   (gb : Ω b) (hy : M.mem Y D)
local_alias "hit" => InFiber M Z B R Ω Y
local_alias "ez" => preserves_zfc_l ord Z gen
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
variable (fe : fin E) (index : TapeIndex_d M w E J)

include enum onto hw py ord top names step big reg hy fe index in
theoremₛ pick_box (hp : M.mem p B) (cu : Clopen_d M w P U) (ne : ∃ u, M.mem u U)
    (hm : M.mem m w) (sep : ∀ u, M.mem u U → SeparatedTapes_d M w E J m u)
    (rev : M.mem w i ↔ ¬ M.mem w j) (no : ¬ ForceSide_d M B R b w Y U p j) :
    ∃ I Q q, M.MemberSubset I U ∧ (∃ x, M.mem x I) ∧ CellRow_d pairs w P E Q ∧
      TrackBox_d M w P J Q I ∧ M.mem q B ∧ ent q p R ∧ ForceSide_d M B R b w Y I q i := by
  obtain_dep ⟨H,fh,cl,apart,un,nh,grid⟩ := box_partition Z hw py fe index cu ne hm sep
  apply Classical.byContradiction
  intro none
  refine no (side_join Z enum onto hw py ord top names step big reg hy hp fh cl apart ?_ un nh)
  intro I hi
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨q,hq,qp,side⟩ := opposite_side ord hp rev bad
  obtain_dep ⟨sub,non,Q,row,box⟩ := grid I hi
  exact none ⟨I,Q,q,sub,non,row,box,hq,qp,side⟩

include ord step big reg gen va vt gb hy chk in
theoremₛ dominant_side (random : Full_d (pairing ez) (ι w) P' A' T')
    (hx : M.mem x C) (xp : KPair_d M x p s) (gp : Ω p)
    (vs : Qval_d M B R B Ω s s') (hs : (Ext).mem s' A')
    (ex : RandomInput.Expand_d (Ext) (ι w) P' (ι U) u')
    (dom : DominatesBox_d (pairing ez) (ι w) P' u' s')
    (yes : M.mem w i → M.mem x Y) (no : ¬ M.mem w i → AvoidsEvent_d M S Y x)
    (rev : M.mem w j ↔ ¬ M.mem w i) : ¬ ForceSide_d M B R b w Y U p j := by
  intro side
  have law := side_value Z ord step reg gen hy ι chk gp side
  by_cases wi : M.mem w i
  · exact rev.mp (law.mpr ⟨s',⟨x,p,s,yes wi,gp,xp,vs⟩,
      (majority_iff ez random.2.1.1 ex).mpr dom.1⟩) wi
  obtain_dep ⟨r,hr,pos⟩ := law.mp (rev.mpr wi)
  have apart := no_fiber_overlap Z ord step big reg gen va vt hy hx xp gp vs (no wi) hr
  have hr' : (Ext).mem r A' := by
    obtain_dep ⟨y,q,u,hy',gq,yq,vu⟩ := hr
    exact (two_step_fiber_l ord zf gen step gb va r).mpr
      ⟨y,q,u,(((reg.1 Y).mp hy).1 y hy').1,gq,yq,vu⟩
  have ze : (Ext).Models ZFC := ez
  obtainₛ I',cut := ⟪z ∈ r | z ∈ s'⟫
  have nul := apart_null ez random hs hr' apart (X := I') (fun z => (cut z).trans and_comm)
  exact pos P' u' random.2.1.1 ex (dom.2 r ⟨I',cut,nul⟩)

include enum onto hw py ord top names step big reg gen va vt vp gb hy chk inj all fe index in
theoremₛ box_from_section (hx : M.mem x C) (xp : KPair_d M x p s) (gp : Ω p)
    (vs : Qval_d M B R B Ω s s') (cl : Clopen_d M w P U)
    (inside : ∀ y, (Ext).mem y s' → InTree_d (Ext) (ι w) (ι U) y)
    (yes : M.mem w i → M.mem x Y) (no : ¬ M.mem w i → AvoidsEvent_d M S Y x) :
    ∃ I Q q, M.MemberSubset I U ∧ (∃ x, M.mem x I) ∧ CellRow_d pairs w P E Q ∧
      TrackBox_d M w P J Q I ∧ M.mem q B ∧ ent q p R ∧ ForceSide_d M B R b w Y I q i := by
  have hp := (gen.proper p gp).1
  have random := read_full_random Z ord gen ι hw py names inj all hp gp va vt vp
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
  obtain_dep ⟨m,U₀,hm,cu,ne,sub,sep,u',ex,dom⟩ :=
    old_majority Z hw py fe index ez ι inj all random hs cl inside
  obtainₛ j,cut := ⟪z ∈ P | z ∉ i⟫
  have rev : M.mem w j ↔ ¬ M.mem w i := (cut w).trans (and_iff_right ((py w).mpr fun _ h => h))
  have bad := dominant_side Z ord step big reg gen va vt gb hy ι chk random hx xp gp vs hs ex dom yes no rev
  have flip : M.mem w i ↔ ¬ M.mem w j := ⟨fun h l => rev.mp l h,
    fun h => Classical.byContradiction fun l => h (rev.mpr l)⟩
  obtain_dep ⟨I,Q,q,small,non,row,box,hq,qp,side⟩ :=
    pick_box Z enum onto hw py ord top names step big reg hy fe index hp cu ne hm sep flip bad
  exact ⟨I,Q,q,fun x h => sub x (small x h),non,row,box,hq,qp,side⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
