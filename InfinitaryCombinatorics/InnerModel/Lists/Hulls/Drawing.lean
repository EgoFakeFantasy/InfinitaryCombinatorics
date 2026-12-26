import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Tracking

/-! # Recovering the elementary map from a membership copy

The club in the range lets the collapse identify the source predicate.
The next level in the drawing is then an actual measured successor.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {τ : Ra_measured_m k w μ P X Y O}
variable (site : WindowSite k w χ μ β s P X) (dst : Ra_measured_m k w μ P X Y O)

include site dst
theoremₛ WindowSite.draw (cl : Ra_tclosed_d X dst.G U)
    (su : M.MemberSubset s U) (mu : M.mem μ U)
    (cd : Oc_club_d μ D) (du : M.MemberSubset D U) :
    ∃ N B b j, ClubCollapse k P μ X dst.V U N B b j :=
  club_collapse Z site.omega (site.wm C) site.regular site.filter dst.old dst.layer
    dst.cut dst.rank dst.order dst.model dst.base cl
    (fun _ h => su _ (site.ws C _ h)) mu cd du

theoremₛ Drawing.collapse (cl : Ra_tclosed_d X dst.G U)
    (a : Drawing (M := M) P μ s U N W j) :
    ∃ B b, ClubCollapse k P μ X dst.V U N B b j := by
  haveₛ⟨su,mu,⟨D,cd,du⟩,tn,_,copy⟩ := a
  haveₛ⟨N',B,b,j',col⟩ := site.draw C dst cl su mu cd du
  obtain ⟨rfl,rfl⟩ := copy.unique Z (col.copy (Z := Z)) tn (ja_value_trans_l K₀ col.level)
  exact ⟨B,b,col⟩

theoremₛ Drawing.source (cl : Ra_tclosed_d X dst.G U)
    (a : Drawing (M := M) P μ s U N W j) :
    ∃ Q b, ∃ src : Ra_measured_m k w μ P N W Q,
      ClubCollapse k P μ X dst.V U N src.V b j := by
  haveₛ⟨B,b,col⟩ := a.collapse C site dst cl
  have tn := ja_value_trans_l K₀ col.level
  have mn := col.onto.1.1.input_mem_of_pairMember col.top
  have un := tn _ mn
  haveₛ⟨Q,⟨src⟩⟩ := ra_measured_l Z site.omega (un _ (site.wm C))
    dst.ordinal un dst.meet col.ordinal col.level a.2.2.2.2.1
  obtain rfl := ra_cut_unique_l Z.1 col.trace src.cut
  exact ⟨Q,b,src,col⟩

theoremₛ WindowSite.base_tracks :
    Tracks (M := M) P μ s X dst.G dst.G ∧ Tracks (M := M) P μ s X dst.G dst.H := by
  have both U N W j (cl : Ra_tclosed_d X dst.G U) (a : Drawing (M := M) P μ s U N W j) :
      ∃ Q, ∃ src : Ra_measured_m k w μ P N W Q,
        Ra_comm_d j src.G dst.G ∧ Ra_comm_d j src.H dst.H := by
    haveₛ⟨Q,b,src,col⟩ := a.source C site dst cl
    haveₛ⟨_,_,_,_,sn,sx,m⟩ := col.emb
    have eq : src.z = dst.z := Z.1.eq_of_same_members _ _ fun x =>
      iff_of_false (src.zero x) (dst.zero x)
    have g : Ra_grade_d k w src.V N src.L dst.z src.G src.H := eq ▸ src.base
    exact ⟨Q,src,m.grade_l Z site.omega src.old src.layer dst.old dst.layer src.rank src.order
      dst.rank dst.order sn sx col.onto g dst.base cl⟩
  constructor
  · intro U N W j cl a
    haveₛ⟨_,src,comm,_⟩ := both U N W j cl a
    exact ⟨src.G,(src.base.mem_l Z src.omega src.old src.layer src.model src.step src.cut
      src.rank src.order).1,fn0_of_function_l k src.base.functions_l.1,comm⟩
  · intro U N W j cl a
    haveₛ⟨_,src,_,comm⟩ := both U N W j cl a
    exact ⟨src.H,(src.base.mem_l Z src.omega src.old src.layer src.model src.step src.cut
      src.rank src.order).2,fn0_of_function_l k src.base.functions_l.2,comm⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
