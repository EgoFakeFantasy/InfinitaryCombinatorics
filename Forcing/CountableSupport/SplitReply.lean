import SplitReaders

/-! Quotient moves for all tables in one fixed family. -/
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

variable (M : Structure.{u}) in
set_predicate BothBits_d / bothBits_m (ω b H X i r) in M :=
  ⟪(∃ a ∈ ω, i ∈ a ∧ a ∈ X ∧ rowHit_sat_l(H,b,a,r)) ∧
    ∃ c ∈ ω, i ∈ c ∧ ¬ c ∈ X ∧ rowHit_sat_l(H,b,c,r)⟫

/-- One active N-condition for both colours in an arbitrary
quotient. The second hit is chosen below the first. -/
def Responds (ω b B R D V N P : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
    ∀ X, SplitsLift Z ω b B R N X U → ∀ H, M.mem H P → M.mem H N →
      OpenRows_d M ω D V H → ∀ i, M.mem i ω →
      ∀ q, M.mem q N → Active M B D V U q →
        ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ BothBits_d M ω b H X i r

theoremₛ respond (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M K)
    (trans : M.TransitiveSet K) (row : Row_stage_d M α B R b)
    (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (sel : Chooser Z setSchema K b f) (fn : M.mem f N)
    (pick : Chooser Z markSchema K b g) (gn : M.mem g N)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N ω)
    (dn : Inside M K N D) (vn : Inside M K N V)
    (trace : Traced M N b D) (room : M.MemberSubset P K) (hb : M.mem b ω) :
    Responds Z ω b B R D V N P := by
  intro m master U gen gm X cuts H hp hn openH i hi q qn active
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen
    (gen.upward m b gm row.base (row.top m master.1))
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name vg e chk
  have both {z} (hz : Active M B D V U z) (zn : M.mem z N) :=
    hull_colours Z hull closed trans row O link gen master gm e chk full inj filter (cuts e chk)
      sel fn pick gn bn rn wn dn vn ⟨room H hp,hn⟩ trace (openH.rich z) hz.1 hz zn (O.refl z hz.1) hb hi
  obtain_dep ⟨a,ha,ia,ax,r,rn,hr,rq,left⟩ := (both active qn).1
  obtain_dep ⟨c,hc,ic,cx,s,sn,hs,sr,right⟩ := (both hr rn).2
  exact ⟨s,sn,hs,O.trans s r q hs.1 hr.1 active.1 sr rq,
    ⟨a,ha,ia,ax,openH.2 r hr.1 s hs.1 sr b a left⟩,c,hc,ic,cx,right⟩

/-- The read and reply statements supplied uniformly by one seed.
A is the common upper bound for the carriers of the rows. -/
def Prepared (ω b F T N P A : M.Domain) : Prop :=
  (∀ α B R, M.mem α N → Entry_d M α B F → Entry_d M α R T →
    M.MemberSubset B A → ReadsHull Z ω b B R N P) ∧
  ∀ α B R γ D V, M.mem α N → M.mem γ N → Entry_d M α B F → Entry_d M α R T →
    Entry_d M γ D F → Entry_d M γ V T → Row_link_d pairs α B R D V →
      Responds Z ω b B R D V N P

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
