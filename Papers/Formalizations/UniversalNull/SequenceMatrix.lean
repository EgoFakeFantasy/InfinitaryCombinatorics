import Formalizations.UniversalNull.SequenceName
import Formalizations.UniversalNull.MatrixCapture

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
variable (ord : Cond_order_d M B R B) (hb : M.mem b B)
local_alias "Ext" => extension_l M zf B R B
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

def MatrixDown (M : Structure.{u}) (w c B R H : M.Domain) : Prop :=
  ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p)

variable {Ω : M.Domain → Prop}

def MatrixReads (ι : M.Domain → (Ext Ω).Domain) (H c w : M.Domain)
    (F : (Ext Ω).Domain) : Prop :=
  ∀ i, M.mem i c → ∀ x, Entry_d (Ext Ω) (ι i) x F → ∀ n, M.mem n w →
    ((Ext Ω).mem (ι n) x ↔ ∃ p, Ω p ∧ RowBit_d M H i n p)

include ord hb in
theoremₛ sequence_matrix (nx : Name_d M B X) (c k w : M.Domain) :
    ∃ H, MatrixDown M w c B R H ∧ ∀ Ω, ∀ gen : Generic_d M B R B Ω, Ω b →
      ∀ ι : M.Domain → (Ext Ω).Domain, (∀ x r, Check_d M b x r → Qval_d M B R B Ω r (ι x)) →
      (∀ x y, (Ext Ω).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y) →
      ∀ Y, Qval_d M B R B Ω X Y → ∀ P,
      (Ext Ω).IsPowerSetOf P (ι w) → (Ext Ω).IsCardinalSuccessor (ip (preserves_zfc_l ord Z gen)) (ι c) (ι k) →
      (Ext Ω).CardinalLessOrEqual (ip (preserves_zfc_l ord Z gen)) (ι c) P →
      ∃ F, (Ext Ω).IsSetInjectionFromTo (ip (preserves_zfc_l ord Z gen)) F (ι c) P ∧
        ((Ext Ω).MemberSubset Y P → ¬ (Ext Ω).CardinalLessOrEqual (ip (preserves_zfc_l ord Z gen)) Y (ι k) →
          ∀ i x, Entry_d (Ext Ω) i x F → (Ext Ω).mem x Y) ∧
        MatrixReads Z (Ω := Ω) ι H c w F := by
  obtain_dep ⟨t,nt,spec⟩ := sequence_name Z ord hb nx c k w
  obtainₛ A,pr := ⟪c × w⟫ using pairs
  obtain_dep ⟨H,K,bits,meaning⟩ := RowQuotient.name_bits Z ord A b t
  refine ⟨H,?_,?_⟩
  · rintro i _ n _ p q hp qp ⟨x,kx,xp⟩
    exact ⟨x,kx,(bits.down _ _ hp qp.1 qp.2.2 _).1 xp⟩
  intro Ω gen gb ι chk full Y vy P power sc size
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨U,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) nt
  obtain_dep ⟨Q,F,powQ,ff,inside,rule⟩ := spec Ω gen ι chk Y vy P power sc size U vu
  have eq := ez.1.eq_of_same_members Q P fun x => (powQ x).trans (power x).symm
  subst Q
  refine ⟨F,ff,inside,?_⟩
  intro i hi x ix n hn
  have hn' := (full w _).mpr ⟨n,hn,rfl⟩
  rw [←rule _ _ ix _ hn']
  constructor
  · obtain_dep ⟨r,kr⟩ := (pairs).total i n
    rintro ⟨y,ky,yu⟩
    have eq' : y = ι r := kpair_unique_l _ ez.1 ky (image_kpair_l ι full kr)
    obtain_dep ⟨p,gp,rp⟩ := (meaning Ω gen gb ι chk U vu r ((pr _).mpr ⟨i,hi,n,hn,kr⟩)).1.mp (eq' ▸ yu)
    exact ⟨p,gp,r,kr,rp⟩
  rintro ⟨p,gp,r,kr,rp⟩
  exact ⟨ι r,image_kpair_l ι full kr,(meaning Ω gen gb ι chk U vu r
    ((pr _).mpr ⟨i,hi,n,hn,kr⟩)).1.mpr ⟨p,gp,rp⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
