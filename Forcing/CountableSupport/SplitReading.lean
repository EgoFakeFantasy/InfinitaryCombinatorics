import SplitPadding
import MillerSplitter

/-! Reading an infinite real by an old table with dense tails. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

section
variable (M : Structure.{u})

set_predicate TableSet_d / tableSet_m (ω D V P Q) in M :=
  ⟪∀ H, H ∈ Q ↔ H ∈ P ∧ openRows_sat_l(ω,D,V,H)⟫

set_predicate Decodes_d / decodes_m (ω j G Y H) in M :=
  ⟪∀ n ∈ ω, n ∈ Y ↔ ∃ r ∈ G, rowHit_sat_l(H,j,n,r)⟫
end

/-- A ground table for an individual infinite real. The forcing
condition deciding infinitude can depend on the actual generic. -/
theoremₛ table_read (hw : M.IsOmega ω) (row : Row_stage_d M α B R b)
    (gen : Generic_d M B R B U) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B U c (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    (prod : M.IsCartesianProduct pairs W ω ω) (prod' : M.IsCartesianProduct pairs L W A)
    (sub : M.MemberSubset B A) (power : M.IsPowerSetOf P L)
    (set : TableSet_d M ω B R P Q) (hj : M.mem j ω)
    {Y : (later).Domain} (big : InfiniteReal_d (later) (e ω) Y) :
    ∃ H, M.mem H Q ∧ ∀ n, M.mem n ω → (e n ∈ Y ↔ ∃ r, U r ∧ RowHit_d M H j n r) := by
  obtain_dep ⟨F,read⟩ := Miller.read_table Z row.order gen row.base e chk ω Y
  obtain_dep ⟨H,subH,rich,law⟩ := padded_table Z hw row.order prod prod' sub F
  refine ⟨H,(set H).mpr ⟨(power H).mpr subH,rich⟩,?_⟩
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  intro n hn
  constructor
  · intro yes
    obtain_dep ⟨r,gr,bit⟩ := (read n hn).mp yes
    have hr := (gen.proper r gr).1
    exact ⟨r,gr,(law j hj n hn r hr).mpr (.inl ⟨r,hr,row.order.refl r hr,bit⟩)⟩
  rintro ⟨r,gr,h⟩
  rcases (law j hj n hn r (gen.proper r gr).1).mp h with ⟨p,hp,rp,bit⟩ | ⟨i,hi,no⟩
  · exact (read n hn).mpr ⟨p,gen.upward r p gr hp rp,bit⟩
  obtain_dep ⟨x,hx,ix⟩ := big.2 _ (mem.mpr hi)
  obtain ⟨m,hm,rfl⟩ := (full ω x).mp (big.1 x hx)
  obtain_dep ⟨p,gp,bit⟩ := (read m hm).mp hx
  obtain_dep ⟨s,gs,sr,sp⟩ := gen.directed r p gr gp
  exact (no m hm (mem.mp ix) s (gen.proper s gs).1 sr ⟨p,(gen.proper p gp).1,sp,bit⟩).elim

include Z in
theoremₛ row_hit_image {E : Structure.{u}} (ext : Extensional E) (e : M.Domain → E.Domain)
    (full : ∀ a z, E.mem z (e a) ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e) :
    RowHit_d M H j n r ↔ RowHit_d E (e H) (e j) (e n) (e r) := by
  obtain_dep ⟨c,cc⟩ := (pairs).total j n
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ext
  constructor
  · rintro ⟨a,code,ar⟩
    exact ⟨e a,image_kpair_l e full code,(edge a r H).mp ar⟩
  rintro ⟨a,code,ar⟩
  have eq := kpair_unique_l E ext code (image_kpair_l e full cc)
  exact ⟨c,cc,(edge c r H).mpr (eq ▸ ar)⟩

include Z in
theoremₛ decode_iff {E : Structure.{u}} (ext : Extensional E) (e : M.Domain → E.Domain)
    (full : ∀ a z, E.mem z (e a) ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G Y : E.Domain} (filter : ∀ z, E.mem z G ↔ ∃ x, U x ∧ e x = z) :
    Decodes_d E (e ω) (e j) G Y (e H) ↔
      ∀ n, M.mem n ω → (E.mem (e n) Y ↔ ∃ r, U r ∧ RowHit_d M H j n r) := by
  have mem {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have bits n : (∃ z, E.mem z G ∧ RowHit_d E (e H) (e j) (e n) z) ↔
      ∃ r, U r ∧ RowHit_d M H j n r := by
    constructor
    · rintro ⟨z,hz,hit⟩
      obtain ⟨r,gr,rfl⟩ := (filter z).mp hz
      exact ⟨r,gr,(row_hit_image Z ext e full inj).mpr hit⟩
    rintro ⟨r,gr,hit⟩
    exact ⟨e r,(filter _).mpr ⟨r,gr,rfl⟩,(row_hit_image Z ext e full inj).mp hit⟩
  refine ⟨fun h n hn => (h _ (mem.mpr hn)).trans (bits n),?_⟩
  intro h x hx
  obtain ⟨n,hn,rfl⟩ := (full ω x).mp hx
  exact (h n hn).trans (bits n).symm

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
