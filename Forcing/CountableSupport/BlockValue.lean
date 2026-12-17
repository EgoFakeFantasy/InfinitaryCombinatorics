import BlockGround
import BlockRows
import BlockSentence
import WeakValue

/-! Computing splitting and simultaneous splitting at the first successor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable {κ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Simultaneous splitting gives the upper bound. In the reverse
direction every smaller family misses some infinite set. -/
theoremₛ least (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (size : M.CardinalLessOrEqual pairs X κ) (split : OmegaSplit_d M w X) :
    Values.SplitLeast_d pairs w κ := by
  refine ⟨one.isCardinal zf pairs,⟨X,size,OmegaSplit_d.splitting Z split⟩,?_⟩
  rintro μ lt A ⟨f,hf⟩
  obtain_dep ⟨g,hg⟩ := (one.2 μ (one.1.mem lt)).mp lt
  exact (Mathias.countable_unsplit Z hw (ZF.exists_compositionInjection zf pairs hf hg)).not_splitting

/-- The CH family stays uncountable by properness, while the interval
test keeps the exceptions countable for each new row sequence. -/
theoremₛ one {θ : UnarySchema 2} (spec : Definable.IsCCC.{u} θ)
    (keep : Derives ZFC (forced θ)) (ground : GroundCH_d pairs w κ γ P)
    (it : Row_iteration_d pairs false w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {v l} (nat : (later).IsOmega v)
    (first : (later).IsHartogsNumber (pairing ez) l v) :
    Values.SplitLeast_d (pairing ez) v l ∧
      ∃ S, (later).CardinalLessOrEqual (pairing ez) S l ∧ OmegaSplit_d (later) v S := by
  obtain ⟨hw,hk,_,power,ch⟩ := ground
  obtain_dep ⟨X,⟨j,hj⟩,large,sub,thin⟩ := family Z hw hk power ch
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  have pr := ccc_proper_l row.order Z hw (Definable.chain Z θ spec hw it γ D V hd hv)
  obtain_dep ⟨_,e,chk,all,inj,wn,real,countOld,_,_⟩ :=
    proper_extension_l row.order Z gen hw pr gb hk
  have eq := WeakBounding.same_first ez wn real nat first
  rw [← eq.1,← eq.2]
  have old := preserves Z θ keep hw thin it hd hv gen
  have split := omega_split ez wn ((checked_iff Z row.base ez e chk).mp old)
    (fun count => large ((countOld X).mp count)) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (all X y).mp hy
      exact (subset_iff e inj all).mpr (sub x hx))
  have size : (later).CardinalLessOrEqual (pairing ez) (e X) (e κ) :=
    ⟨e j,image_injection_l e inj all hj⟩
  exact ⟨least ez wn real size split,e X,size,split⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
