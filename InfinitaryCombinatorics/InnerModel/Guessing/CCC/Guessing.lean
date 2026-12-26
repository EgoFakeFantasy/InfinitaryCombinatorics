import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Sequence
import InfinitaryCombinatorics.InnerModel.Guessing.Equivalence

/-! # Reflection of G and preservation of its failure

A new club contains an old club, and the simultaneous cover retains
the original indices. It suffices to test the new sequence on the
images of old cofinal sets. A hit there reflects by finite bounds.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {B R z b w κ μ d t : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (C : M.Models ZFC) (g : Generic_d M B R z U)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "E" => extension_l M Z B R z U
local_alias "D" => preserves_zfc_l O C g
local_alias "W" => ZFC.models_zf_l D
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (hw : M.IsOmega w) (hc : Ccc_d M I w B R z) (hb : U b) (j : Ground M E)
variable (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
include O C g hw hc hb j check
variable {ν χ : M.Domain}

theoremₛ reflect_g (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (guess : ObjectG J (j.val w) (j.val ν) (j.val μ)) : ObjectG I w ν μ := by
  obtain_dep ⟨F,H,seq,cl,hit⟩ := guess
  obtain_dep ⟨K,club,kh⟩ := ccc_club_ground_l O C g hw wm hc hb j.val j.inj j.full check reg cl
  obtain_dep ⟨D₀,ground,cov⟩ := cover_sequence O C g hw hc hb j check
    (reg.isCardinal.1.transitive w wm) seq
  obtain_dep ⟨_,dn⟩ := ground.1
  refine ⟨D₀,K,ground,club,?_⟩
  intro γ m cf X test
  have cf' := preserve_cofinality O C g hw hc hb j check cf
  obtain_dep ⟨a,ag,Y,ay,h⟩ := hit _ (kh _ (j.mem.mpr m)) cf' _ (j.test C D test)
  obtain_dep ⟨i,ig,rfl⟩ := (j.full γ a).mp ag
  obtain_dep ⟨T,_,it⟩ := dn.2.2 i (reg.isCardinal.1.transitive γ (club.1.1 γ m) i ig)
  exact ⟨i,ig,T,it,j.hit_down C D hw (ground.2 i T it).2 (cov i T it Y ay) h⟩

theoremₛ preserve_not_g (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (bad : ¬ ObjectG I w ν μ) : ¬ ObjectG J (j.val w) (j.val ν) (j.val μ) :=
  fun guess => bad (reflect_g O C g hw hc hb j check wm reg guess)

/-- Only a ground-model meeting family at χ is required. -/
theoremₛ preserve_not_pr (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (bad : ¬ LocalPr I w μ ν) :
    ¬ LocalPr J (j.val w) (j.val μ) (j.val ν) := by
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wm := (next.2 w (hw.isOrdinal k)).mpr inf.2
  have reg' := ccc_regular_cardinal_l O C g hw wm hc hb j.val j.inj j.full check reg
  have no : ¬ ObjectG I w ν μ := fun h => bad (pr_of_g C hw wc cc next one meet h)
  exact fun pr => preserve_not_g O C g hw hc hb j check wm reg no
    (g_of_pr D (j.omega C D hw) (j.mem.mpr wm) reg' pr)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
