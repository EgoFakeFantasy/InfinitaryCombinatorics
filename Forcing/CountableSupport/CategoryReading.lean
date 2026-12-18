import CategoryWitness

/-! Reading a name for an arbitrary sequence of dense open sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open RowQuotient Bounding

/-- If the interpreted row is dense, every condition in this generic
sees possible positive decisions on a dense set of words. -/
theoremₛ read_live {L : Structure.{u}} (nz : L.Models ZFC)
    (e : M.Domain → L.Domain) (inj : Function.Injective e)
    (all : ∀ a y, L.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    {G : M.Domain → Prop} (gen : Generic_d M D V D G)
    (prod : M.IsCartesianProduct pairs P w S) (bits : Bits M P D V H K)
    {R : L.Domain} (dense : DenseRows_d L (e w) (e S) R)
    (read : ∀ u, M.mem u P → (L.mem (e u) R ↔ ∃ q, G q ∧ Entry_d M u q H))
    (hi : M.mem i w) (gr : G r) : LiveRow_d M S D V H r i := by
  intro s hs
  have mem {a b} : L.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  obtain_dep ⟨y,hy,sub,v,iv,hv⟩ := dense _ (mem.mpr hi) _ (mem.mpr hs)
  obtain ⟨t,ht,rfl⟩ := (all S y).mp hy
  obtain_dep ⟨u,ut⟩ := (pairs).total i t
  have eq := kpair_unique_l L nz.1 iv (image_kpair_l e all ut)
  obtain_dep ⟨q,gq,mark⟩ := (read u ((prod u).mpr ⟨i,hi,t,ht,ut⟩)).mp (eq ▸ hv)
  obtain_dep ⟨p,gp,pr,pq⟩ := gen.directed r q gr gq
  have hp := (gen.proper p gp).1
  exact ⟨t,ht,(subset_iff e inj all).mp sub,p,hp,pr,u,ut,
    (bits.down q p (gen.proper q gq).1 hp pq u).1 mark⟩

/-- The code R is arbitrary in the extension. Only its tests on
ω × ω^{<ω} have to be read from the name. -/
theoremₛ read_meets {L : Structure.{u}} (nz : L.Models ZFC)
    (e : M.Domain → L.Domain) (inj : Function.Injective e)
    (all : ∀ a y, L.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    {G : M.Domain → Prop} (gen : Generic_d M D V D G)
    (prod : M.IsCartesianProduct pairs P w S) (bits : Bits M P D V H K)
    {R : L.Domain} (dense : DenseRows_d L (e w) (e S) R)
    (read : ∀ u, M.mem u P → (L.mem (e u) R ↔ ∃ q, G q ∧ Entry_d M u q H))
    (hit : ∀ i, M.mem i w → ∃ r, G r ∧ Enter_d M S D V H x i r) :
    Meets_d L (e w) (e S) R (e x) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨r,gr,yes⟩ := hit i hi
  obtain_dep ⟨t,ht,tx,u,ut,mark⟩ := yes (read_live Z nz e inj all gen prod bits dense read hi gr)
  exact ⟨e t,(image_member_l e inj all).mpr ht,⟨e u,image_kpair_l e all ut,
    (read u ((prod u).mpr ⟨i,hi,t,ht,ut⟩)).mpr ⟨r,gr,mark⟩⟩,(subset_iff e inj all).mpr tx⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
