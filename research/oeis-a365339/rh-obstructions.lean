import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Data.Nat.Prime.Factorial

/-!
# A consequence of the RH prime-interval bound for monotone totients

The only analytic premise is Theorem 5 of Carneiro, Milinovich and Soundararajan,
https://doi.org/10.4171/CMH/467. Independent verification of the Lean proof
of RH is documented at https://math.mit.edu/~drew/grh/. The finite interval
and all subsequent deductions are checked directly here.
-/

open Finset
namespace A365339PrimeIntervals

/-- The short-interval conclusion of Carneiro, Milinovich and Soundararajan,
Theorem 5 of *Fourier optimization and prime gaps*, applied under RH. -/
def ShortPrimeIntervals : Prop := ∀ x : ℝ, 4 ≤ x →
  ∃ q : ℕ, q.Prime ∧ x ≤ q ∧ (q : ℝ) ≤ x + (22/25 : ℝ) * Real.sqrt x * Real.log x

/-- All multiples of d below d·m are excluded from the totient count. -/
theorem totient_plus_cofactor {d m : ℕ} (hd : 2 ≤ d) :
    (d*m).totient + m ≤ d*m := by
  let U := (range (d*m)).filter (fun x => (d*m).Coprime x)
  let V := (range m).image (fun k => d*k)
  have cardV : V.card = m := by
    rw [show V = (range m).image (fun k => d*k) by rfl,
      card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by omega) eq), card_range]
  have dis : Disjoint U V := disjoint_left.mpr (by
    intro x unit v
    obtain ⟨k, _, rfl⟩ := mem_image.mp v
    exact Nat.not_coprime_of_dvd_of_dvd (show 1 < d by omega)
      (dvd_mul_right d m) (dvd_mul_right d k) (mem_filter.mp unit).2)
  have sub : U ∪ V ⊆ range (d*m) := by
    intro x hx
    rcases mem_union.mp hx with u | v
    · exact (mem_filter.mp u).1
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp v
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) (by omega))
  have count := card_le_card sub
  rw [card_range, card_union_of_disjoint dis, cardV] at count
  exact count

/-- For n=d·m, any sufficiently large cofactor m makes the interval wide
enough for the published RH estimate. This also covers unequal semiprimes. -/
theorem prime_of_wide_cofactor (short : ShortPrimeIntervals) {n d m : ℕ}
    (product : d*m=n) (hd : 2 ≤ d) (start : 2 ≤ n.totient)
    (width : (22/25 : ℝ) * Real.sqrt n * Real.log n + 2 < m) :
    ∃ q, n.totient+1 < q ∧ q < n ∧ q.Prime := by
  let x : ℕ := n.totient + 2
  have room : n.totient + m ≤ n := product ▸ totient_plus_cofactor (m := m) hd
  have nlarge : 2 ≤ n := start.trans (Nat.totient_le n)
  have rn : (2:ℝ) ≤ n := by exact_mod_cast nlarge
  have nonneg : 0 ≤ (22/25 : ℝ) * Real.sqrt n * Real.log n :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg (by linarith))
  have two : 2 < m := by exact_mod_cast (show (2:ℝ) < m by linarith)
  have xn : x ≤ n := by dsimp [x]; omega
  have xr : (x:ℝ) ≤ n := by exact_mod_cast xn
  have xl : (4:ℝ) ≤ x := by exact_mod_cast (show 4 ≤ x by dsimp [x]; omega)
  obtain ⟨q, prime, lo, hi⟩ := short x xl
  have mono : (22/25:ℝ)*Real.sqrt x*Real.log x ≤ (22/25:ℝ)*Real.sqrt n*Real.log n := by
    gcongr
  have rl : (x:ℝ) + (m:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast (show x+m ≤ n+2 by dsimp [x]; omega)
  have above : x ≤ q := by exact_mod_cast lo
  have below : q < n := by exact_mod_cast (show (q:ℝ) < n by linarith)
  exact ⟨q, above, below, prime⟩

/-- Above 16^6, a cofactor with m³ ≥ n² exceeds the explicit RH error term,
including the two units needed for the strict left endpoint. -/
theorem width_for_three_factors {n m : ℕ} (big : 16777216 ≤ n) (cube : n^2 ≤ m^3) :
    (22/25 : ℝ) * Real.sqrt n * Real.log n + 2 < m := by
  let y := (n : ℝ) ^ ((6:ℝ)⁻¹)
  have pos : 0 < y := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  have value : y^6 = (n:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide : (6:ℕ) ≠ 0)
  have ybig : 16 ≤ y := by
    by_contra! lt
    have small := pow_lt_pow_left₀ lt pos.le (by decide : (6:ℕ) ≠ 0)
    rw [value] at small
    norm_num at small
    exact (not_lt_of_ge (by exact_mod_cast big)) small
  have root : Real.sqrt n = y^3 := by
    rw [← value, show y^6 = (y^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have logn : Real.log (n:ℝ) = 6*Real.log y := by rw [← value, Real.log_pow]; norm_num
  have log16 : Real.log 16 < 2.8 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have line := Real.log_le_sub_one_of_pos (div_pos pos (by norm_num : (0:ℝ)<16))
  rw [Real.log_div pos.ne' (by norm_num)] at line
  have error : (22/25:ℝ)*Real.log n ≤ y-1 := by rw [logn]; linarith
  have sufficient : y^4 ≤ (m:ℝ) := by
    by_contra! lt
    have h := pow_lt_pow_left₀ lt (by positivity) (by decide : (3:ℕ) ≠ 0)
    have eq : (y^4)^3 = (n:ℝ)^2 := by rw [← value]; ring
    rw [eq] at h
    exact (not_lt_of_ge (by exact_mod_cast cube)) h
  have margin : (2:ℝ) < y^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) ybig 3]
  have mul := mul_le_mul_of_nonneg_left error (show 0 ≤ y^3 by positivity)
  rw [root]
  nlinarith

theorem cube_of_three_factors {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    (a*(b*c))^2 ≤ (b*c)^3 := by
  have small := Nat.mul_le_mul ab (ab.trans bc)
  calc
    (a*(b*c))^2 = (a*a) * ((b*c)^2) := by ring
    _ ≤ (b*c) * ((b*c)^2) := Nat.mul_le_mul_right _ small
    _ = (b*c)^3 := by ring

/- The finite interval needs only one prime per band of endpoints. A row
(q,h) certifies that q works up to h when the cofactor satisfies m³ ≥ n². -/
private def factorial4096 : ℕ := 0x421d413cb7790180a8a6321b1ad1c64933123ae63536771095e2bd9f0c02a3c58167b5724a408ce597624ff8d79acba31f9756d7ce2b57abd47d9724979298f06e8a77bec0c8c677243452740b6efc034660a201b7ee42c9ab1bdb90db98f71bb64495e731ad9edd1e0a89ec11762368a4b7da7f7d22b242aacb404a6330c000ab84a057f7ea057566e5f837fd6d0e8c7142fd79718d51e3c7e418c4ab7d2a99ef73258d96a377c55e73922775276b6609078ecfa20f1f269a3e8148556af5b4c150e0b926883db7df23fa82a5a1d02bea5533f76dce908f319e31ee76245d4581882f7ccb2f50d5d6983ce25efa5646dae9b349f14e366dbdfaa43adbf2f87ea100159da0389c6a97e1f041397bbde5536a484230e8d62fa8e167a3c019c27844cec197a10a216ebe94c934c141a6745454f20c71fd1f01cb3c95a239ceb70d08b8e14361bd30ef5955de073a53e8f67ebe35a0d0b7a4794980f44f6418edf4ace33e50534b843b7e68396c808defb55b7e43fa0c0c0d8597555a4316b70b412b04bd7964501bfce27abaa37fe815d022650e57fe6974e5d950f749d176336b3998d2790a259da6bed738d1d2db09149e8c81ad702ac9881fd23cdc85bef7ab1c51ae24cf292814361c74a989a62d057eaffffd5188b62131b3e973395d9a0fab718687f63168173e7ef1bc6db452b6cbab8d434993538db72ba82e5882e47d778e6f23ea8255196dff402787ee91c550382a67e28f6c5af1aa11df484258fa04d1cc3b5366f42f8a58b1a7c354b72f22d6dc5c9af5ccb2825a5370312c2f235a4eebeb5719d4d8255051330f6b0b69e37a88a2d6baec4e22b726f1773b44c72513495aebd27efb0ebe39a5880d2867009b57a1313728b1947f47f9975686491c5e877fa1f0b08803b253489a91c960deee1e1ccf6b547819d4c6258e857c64825e66ecbc021778157154978d4780d5de1c534b24e0d9cde0336b542d73f199c68471fece10f79bf9e30d92e5b14b3de654e2f6953dda006cb4811b6384f8ae949df14cff7c76a01e0330417c3cbd04eb5dc87ba31379a33322452aab532987352bc391c8d181bb89a96d3f7b79b5ab1f4800ac0f6bddeb338d823e472d16ca989651365a57481bb13a3925d6e7b580545b0fefc984716e150267c6bf86bf3a37329260f60bbf73d5428ae8a62722d53acf1cd26a6966e3387c5280dfd9c687220d36af69878003435414ff12182e429aabb7d79d5fa07db3d1847e4954d6f2549d6f42359125d31e0ffe6f71c048ee7c1c01e1313f9a550697338aba05852a5ee00c66cdcb578962e64b0204461316391494591e3b3f5fe5856445d4ff4f35716b0f186288a465695d76092d964fb395e3277b35f12052ba09a3cd3e87f179828f4307003572cb6153917d8fb2c60efd422036699467caf57d4121b9658037ce28ee58e669d6d61bd681748541d254491e0e4bc17915f16eb96d3d7d66015730b9d62b5df6a23a32cf5680ded5db45d6bebe99c2d6f11e6f8b528b07f674e5017066ece992fb10ea9b03790b3109fcc47f2838224183574551fed1e9417ab21ad37065aba2882f417c73217a03b41787d6463d92336204fc553d530d2a79c028026c9143de9e26b2ff8c74a0c5443b0acfb2af94e4af2940c34a53e56198c98c5c4e752c8d3be3cfb6d31b719630a51a515b7def2a50bad60d2a26743f7ad41f920bd36bcd60ac7345cfa5d212c326bc3269c475bdcc2728d0e844e7e30d5ae2edf1e38336cf8b9aa6e7e4914a81a66aaf675915c8d97be677b51f3175ad7ba4912c962df5ac1d373b163f7eb6d3154b55e3c2c7964d0ed1c5e599f49492781df8ef0a56cf29a59a435c6743871f8bb836333cf4c5e6db381f6e54cd330bae0e6614343dd81022f7d895ae0f7fc2d5a04c8e1d312f87a484dd05ffb1e271b7f9e7caf0b0ab9cbc7fcbbd34be9a903fc714d7f324a9cee83c29d1acfdb8bbf68263d31b23849640e59c3289f5366a38dca7d5fca62756b4c8c2a668d4cea434dd1bb5d8c6fae0ff2248488ca773d60712d48809621aa1818eedea0d631632dd48a09db9ec00bd7d689aecd6209cc54da31f0014a01607b964b149ea1960cb0f22db12e1dd75d81d8979235651200f1438b851fea695bcb00e00d0c1096d59345e04b3ef2d39aa6b6b046bbe12e49c2e1d7caad78d87d76589fc6a59a08fd8274d35967df568272a390a624488642d54d1ade939a85a45c20bb33d4ff3ee4d9ab544276740f79f69063a389552d8f216b617aa5a69da8ae13581a68e0b7acf05d4d5a21bed61f60c872659971a540cedefe5d795be88a04f28c5e247f54e8b97e3ee8864fa5065e37fab89344754ac25ae43b790c404a90aa448a2aaf0a01f4af7939898dc8b43d05f1dd88eef2de14c36895a21f0b656f19e20bdbcb266133d342a1cb6434677046d4887c554a34f24a63aa2081de847752c86488b58309e61f0f5e01961637fda7ad29b74f91ed7cdc59acc41c3262dba276ef093b331ab0d0d88fac7b5d632a1f2af5522b95242037b06c36cbb57b5e824cfecacb04ac0cf9dfc8e000294a51645206f589d0a7c3833e65eca40fda3e3978f4fb85afe1a6df7343485cc06cf7109347e159b579427f034155b263436592185f37796d575c4940b6b94c2a68c93814f85938a4c20a8d18f964b663b92b57c9ee9030c33530e853d91e01847ac22620ff1592b45ae0a88766b1bf263a5c4ac055c40625458fbd48d79ec1e49589f54a6c670a8ae929c65c1820baf352c6e59f3937dc815d24cbe11c9bb0fe18a8be00530f2f6e9d92cbfbc3962ee03ba8882a11286e29fae2e8f857d66e8ece636c570d360a9e642f8c672ceedd731449d98e950bee4207da9dfff152eda2804a5f7ad53b12081bb52334ca9163a927376e3cd774d8190bab22120d558513ef6e54e5735598b4c91308dcd3fd35c683dbf5b331d72f5e8e859028482769a461e9d0ec79b7c915b3d0e154ebfd62fe413459aee64f292eb8cdb30e1bde0693e0276add9963f61cfec41076d7c8ef2df7ad134b1a159b443643a91b10019c0dccf953d5fb1a49afd83f3b28b7b6522ac3ca9cf1e67c7a2f64a0dbdee334d684911de8882b42bd63d699aae0fea94f96da4765825ed52c248e41fde2743f81579f10edd489feda6a223a572cb42df95ac4b0a6ab9639bf060c39615e42268310eabb145a3870010b28cb73b910493e6ebcfaf64f5888fdcf6d6dfc191dd664af63ef56ad2d8578f361c93f0e163fe9a1856072d50544943dc3cd553069f3f2eedbc92de58b41e82def745afb0429096b52746fde6e938f6b3814e662b4e1220ccd53804bfd0773b7ef7cb8db5ce076379ea64d9809159d8b6ac2ebef97463f0753e8d07d50a7fd713fefc8a6401abf2ddb06d8d661546cd448db9b6fd22c439380f001f64781b969ce85ba00fdc66f658560d7679d15bff85c5473f94b429e7ab61c85f4596212d9703c6e503abc36221ccf051dc1a64f96e7a6e366dc27fbf0c7eeb662d12166fa9c04afc1d0ff5f3780fa5f695ac9f3c9e1415ee3f9d43821712bbfe2201821fa3073b85a94f8cc20043b593676f586042b39421f1cf6ad56945ed4d1089a1f63e683d447a4f4cbacf894636c315b8eb0c9b6be9c90a33419e3853148919b2dbe00a596745e2a6f333a8f80e51450c4e1a67268ffb69e7117b25dc8d8d12ab2ecb9f0349657d0065e7f1d762cdd6a82af3e8b36b210fdbbe4005817d9153211594f0ee244192529736e62b4808e01c76a5398abc3fb654f56eaa7dde254f4ca20927339b0e12c9be70c7a043c06eef83a68a831cc42eb9201270ef977a1081badc3bc751d6c3dbb1051c23aa8b3a7d80d8222b80cacee1e88d551055a9b5be49125dcf918f935045e7e4a85f0866511459effc001eac07ae3d908d1fe85b6bdb2f30523da2b57bfd3218490bde9c4fab07a331afa9d75132e57d9a92b2d9ff976c2c22d26c3c1302754fda1acb63a888a405ac936755493fe6131fc363e792f6f160310798db8317f99f68428be7d8880321c124881a6ecd19f0a9121eafb7313f07f04fcb65bab2d677372d9e9b012ce9ab56cd9dcaefd0de14dab94f048fffa4abd1d17afafaf6f242e6f39eda0cec7436eca3890be542997d6f20f71356c44ee2f6e52c789525e302ac1522b8fea8b984f5dbd18cf9e7941c0852ffc411f965ab25b5f2cf32dce9dbc9f552e58a3c7d4fcdf2f6fc431f04028cad192672a60bd886e1da9fba08ca9bda7d85347efa26b1de5ec5b3ef597c75a35a657f57c29696042cf67217b402277ee05db1871144a991d47fc8ac422ce46223fec792c24e2c5abdb97d9955252e8775a104cabe879052d237f35580627e661c03c39cbfd4e437e40c9bdaaf8b8f3cf29cdfa0f2915eff31096de9ba1158f0e8dc24ec01f8e63d7eff278f7d887fc5428b63755a7da7ccdf5e721b039cba563b23e3d57d58ece95a07e47b9fbfe3e3f6f7ebf8a056f0d45009090b40886a527fbe58682c57a17cec1e2276a20b2132483a28449ddb3b4f3d1f9697b13d2a845459b79fa71d68606dae518a1a7dbf145f3613ec946761b3e59b1980553a4b9704f8cb7f99b558a7ab1e28873ba25fe76861863750824914067cb69d3dd2e6feb25e9bd1080e695f4458019352c00d4a14ce6cf1c48ba894b5e66ba4e95807e220100196461acd2a63596ae91542c637cc0d74dd794bd266fbbb260f4109e8f5bfe68d9f0e9bbaeb285f8efbfaa71e8303e4ff8f25ad80e644d13153e0506d80f164140e36d34f20571562c0f364594abaa633c33ef9789d1522ce87861bf27ea5a87e44f355e66ac373f6d01f44666888773591a939e63d36f6445a2864b7fc073e5879ed741555fae49e7ed455446881178962d13c090aa122bae75d104a13f2bbb329f3fd753b25f68292391317a3928c9b5573dd3da8e6449456d269b2a26ec56b903148c4360024e707424250e887b3467f44b009ebaad49fb6ed0e47adcb8ff0966077fa444cef1b2c17b698619c9a0441e4be07142fdcd9e5fd2e490b2a197084c02cb714e3e28f4c97ae9532584fde5df308f925c98d9fb6a346edd90884c0bb56ebe95e6715747a44710bf6dde776f5c93f045b66a54231e1f446b609dadd243a9ee27d3e99dd9dc21e7a255c34f2ce7c94213812e3ab88c3c623ad135800a52dfd3b40d2b7f7772ef69fb93e10b53d2ab7a2ddbdcbe37436378905df6e8ab78799c7993e9946f9b5ed66f19b242e0c5556c9b5217f3dded2fdc9d78327de9914c3bf3a963d56e9ad0275a765429a7eff2201a477c776f9152153a68ba68461b6bed6c79ef8ba51f3803d9f3e6a0945c22d9ef9cee82f0f4c2ff156cffc93073bf30b676cedb76b8d2c0f7dff8c7e2e1a4c29888cf6990ae0aa30e80127e09987a0a137313173c051696b26ecff94588785b11e89cb646c85e434e7632507b2e4c4a55527b9ab56047cbb52a780dc323bbc79a3198ac3ce5092a3175e5af677c7a793512c4498dea496a19eb84d434a83a6e726d4e3999c28ed910f6c9517283ab6a86bebea3228cda3387f9a09bc467f15124a5c29bae1b7bdbae98d176994d8e63cfcf6eae0fec2870cd0ed5c5c750eff600f831dca890b82e8d5df1d26d28aee3b3ca6c68ff6cfa19f5448f2585b36bd3118b98d0f0d566c1322f3ba4d5dac80bd5ed6ae04aaded5ed9f9dd81df4794a66159a2ba311c7f574fb53e22469800e97f61974677cff2fa26bca5d0fdfc22059a90498b01855185c230d3963907162d5264ea18800ff9a14a6ba83dc163fba01d53c11fae77f572ed6b3e52ebbd8de4aee3fc0b90cb5c946bd1af7c2195e4215e3ecd014b19fdd278533fb6b38d1462654bcc15b79d662ba5131b7c732236e25a6ddd87ad41eebcea73a32f1fbb4a9f955b03afc1e944e0b23e1c43e98d573de74fcb4152c99665993ef9187f18a538fe720c4d2ad65a855c6c802d7a87d21c90d3b0cdafa065bfd84c44d81cc1eb3d1ce07f67fc1b944621223bc5639b39f07c8df87805bd21063eeb64ddd8cf0e73ec498b3fe97f46af91e752b644d7bf4e71ec22f258de58c963f4be0750f0750755cabeaefb9f66dbe8499cd7512c170a96f9d1f96426c5f2461c5c044cfa0632575dfdb734f0d58d73893b37ebf2f62163a26b16b425cd4514fd5ec88d589fa4c06c03e9579678812e2053a6a634798602495984c523ae316b8a1b22f03a31497bf1dbc7d5f65f0fb7a24fc2f937f7e69dcdec1d37819dbcb5674479f197c5246e13bd73d3d20c9aed6cc1068750a6c5d1332dfa0f9b0832ca6b780c162190c82374c9659c30c9bb6a6f18b7f59b56d131db58e679e484300d2437c7ac6a89f7f551b03a45dc6149ebe5f4af7f23f240bb28720f149d237cc5b24405b3d5dff4276730a8e9fcba279785c7ad9039e24ce3890ade82a9bbb0cdf3e609ab737124bc8f40b98edad4eb8d0bd8de1d662ee0d79903eefc0f2afa6e9759b29aec0502fb662bf626fac4dadde316518550f94ab1f50258fa974d4cf31dccf71e7f789a44e5bebf3c61a28edf3257cab7055abf0b179097632f06cd1ee87904a48373f7540515c9dd576d32060b7f8a08def377fe15398d1a221eddac6863bdc5bda82ccef1684faa7e96865e1c8652462428218310e2480fcf36cbcc79cd1b9762f34cf03cb3b488635bc1e29aaa0dbe70328e640dd8d53698fdff3efc5adb39276b5aca1a745ed4dbfc9735589f474f26d397d48fe94f2976d8373a4e76dd2374df0114211e0a7876988a5f28bce0240c25534dd05922c9594173d8de61606b9cf681dbc01c10241c783904843d0455877dc9f7ac0507eb48ac6575cf7677eda5b00665d4de089902ecf4639e726dcc0fbb458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16384 in
private theorem small_prime {q : ℕ} (lo : 2 ≤ q) (hi : q < 16777216)
    (cop : q.gcd factorial4096 = 1) : q.Prime := by
  have fac : (4096).factorial = factorial4096 := by decide +kernel
  rw [← fac] at cop
  change q.Coprime (Nat.factorial 4096) at cop
  rw [Nat.coprime_factorial_iff (by omega)] at cop
  by_contra no
  have sq := Nat.minFac_sq_le_self (by omega : 0 < q) no
  have lb : 4097^2 ≤ q.minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega

private def checkBands (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (16777216 ≤ lo)
  | (q, hi) :: rest =>
    decide (2 ≤ q ∧ q < lo ∧ (hi-q+1)^3 < lo^2) &&
    (q.gcd factorial4096 == 1) && checkBands hi rest

private theorem bands_spec {n m : ℕ} (hi : n < 16777216) (size : n^2 ≤ m^3)
    (bands : List (ℕ × ℕ)) (lo : ℕ) (start : lo ≤ n) (valid : checkBands lo bands = true) :
    ∃ q, q < n ∧ n+1 < q+m ∧ q.Prime := by
  induction bands generalizing lo with
  | nil => simp only [checkBands, decide_eq_true_eq] at valid; omega
  | cons pair rest ih =>
    obtain ⟨q, limit⟩ := pair
    simp only [checkBands, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨⟨⟨two, below, dist⟩, cop⟩, remainder⟩ := valid
    by_cases inside : n < limit
    · have l := Nat.pow_le_pow_left start 2
      have enough : limit-q+1 < m := by
        by_contra! le
        have := Nat.pow_le_pow_left le 3
        omega
      exact ⟨q, by omega, by omega, small_prime two (by omega) cop⟩
    · exact ih limit (by omega) remainder

private def page0 : List (ℕ × ℕ) :=
  [(49999, 51355), (51349, 52729), (52727, 54132), (54121, 55550), (55547, 57001), (56999, 58479),
   (58477, 59982), (59981, 61512), (61511, 63068), (63067, 64650), (64633, 66242), (66239, 67875),
   (67867, 69529), (69499, 71188), (71171, 72887), (72883, 74626), (74623, 76394), (76387, 78186),
   (78179, 80006), (79999, 81854), (81853, 83737), (83719, 85632), (85627, 87568), (87559, 89529),
   (89527, 91527), (91513, 93542), (93529, 95588), (95581, 97670), (97651, 99770), (99767, 101917),
   (101891, 104071), (104059, 106270), (106261, 108503), (108499, 110772), (110771, 113076), (113063, 115400),
   (115399, 117768), (117763, 120164), (120163, 122597), (122579, 125045), (125029, 127528), (127507, 130039),
   (130027, 132592), (132589, 135188), (135181, 137814), (137803, 140470), (140453, 143154), (143141, 145876),
   (145861, 148631), (148627, 151431), (151429, 154269), (154267, 157142), (157141, 160052), (160049, 162995),
   (162989, 165971), (165961, 168980), (168977, 172032), (172031, 175123), (175103, 178232), (178231, 181397),
   (181387, 184590), (184577, 187817), (187793, 191071), (191057, 194373)]

private def page1 : List (ℕ × ℕ) :=
  [(194371, 197725), (197713, 201105), (201101, 204532), (204521, 207991), (207973, 211482), (211469, 215017),
   (214993, 218581), (218579, 222206), (222199, 225866), (225859, 229566), (229561, 233309), (233297, 237085),
   (237073, 240902), (240899, 244769), (244759, 248670), (248657, 252610), (252607, 256602), (256589, 260626),
   (260609, 264688), (264659, 268780), (268777, 272940), (272933, 277139), (277099, 281348), (281339, 285631),
   (285629, 289965), (289957, 294336), (294319, 298742), (298733, 303200), (303187, 307699), (307693, 312249),
   (312241, 316842), (316819, 321465), (321449, 326140), (326119, 330856), (330853, 335635), (335633, 340461),
   (340453, 345327), (345311, 350232), (350219, 355186), (355171, 360185), (360181, 365242), (365231, 370339),
   (370261, 375417), (375413, 380616), (380591, 385841), (385837, 391135), (391133, 396480), (396479, 401874),
   (401867, 407311), (407299, 412792), (412771, 418313), (418303, 423895), (423887, 429528), (429521, 435212),
   (435191, 440932), (440911, 446703), (446657, 452499), (452497, 458390), (458377, 464321), (464311, 470306),
   (470303, 476349), (476347, 482445), (482441, 488591), (488573, 494775)]

private def page2 : List (ℕ × ℕ) :=
  [(494761, 501015), (501013, 507320), (507317, 513676), (513673, 520085), (520073, 526539), (526531, 533050),
   (533033, 539606), (539573, 546200), (546197, 552877), (552859, 559594), (559591, 566380), (566347, 573191),
   (573179, 580078), (580033, 586987), (586981, 593990), (593987, 601052), (601043, 608164), (608161, 615338),
   (615337, 622570), (622561, 629851), (629843, 637189), (637171, 644574), (644569, 652029), (652019, 659537),
   (659531, 667106), (667103, 674736), (674731, 682422), (682421, 690171), (690163, 697971), (697967, 705834),
   (705833, 713759), (713753, 721738), (721733, 729778), (729761, 737865), (737861, 746025), (746023, 754247),
   (754241, 762525), (762499, 770844), (770843, 779249), (779239, 787706), (787697, 796225), (796217, 804806),
   (804803, 813454), (813443, 822156), (822139, 830914), (830911, 839748), (839731, 848630), (848629, 857591),
   (857581, 866606), (866581, 875669), (875663, 884814), (884813, 894028), (894011, 903290), (903269, 912612),
   (912581, 921988), (921959, 931430), (931421, 940957), (940949, 950550), (950531, 960197), (960191, 969922),
   (969919, 979716), (979709, 989572), (989561, 999490), (999451, 1009446)]

private def page3 : List (ℕ × ℕ) :=
  [(1009439, 1019500), (1019479, 1029607), (1029601, 1039796), (1039789, 1050051), (1050041, 1060370), (1060361, 1070758),
   (1070753, 1081218), (1081163, 1091696), (1091687, 1102288), (1102279, 1112948), (1112941, 1123679), (1123669, 1134476),
   (1134467, 1145343), (1145329, 1156274), (1156271, 1167286), (1167277, 1178362), (1178347, 1189502), (1189483, 1200708),
   (1200701, 1211996), (1211983, 1223349), (1223329, 1234766), (1234759, 1246267), (1246261, 1257840), (1257829, 1269480),
   (1269467, 1281190), (1281187, 1292982), (1292971, 1304838), (1304837, 1316776), (1316767, 1328779), (1328777, 1340862),
   (1340861, 1353019), (1353007, 1365239), (1365223, 1377528), (1377517, 1389896), (1389893, 1402346), (1402309, 1414836),
   (1414801, 1427402), (1427401, 1440077), (1440037, 1452788), (1452779, 1465605), (1465591, 1478492), (1478471, 1491448),
   (1491439, 1504491), (1504487, 1517615), (1517611, 1530816), (1530803, 1544084), (1544083, 1557441), (1557433, 1570868),
   (1570859, 1584371), (1584367, 1597956), (1597951, 1611618), (1611613, 1625357), (1625347, 1639169), (1639159, 1653060),
   (1653059, 1667038), (1667033, 1681091), (1681073, 1695210), (1695209, 1709425), (1709387, 1723682), (1723669, 1738044),
   (1738043, 1752497), (1752481, 1767015), (1767011, 1781625), (1781621, 1796316)]

private def page4 : List (ℕ × ℕ) :=
  [(1796309, 1811085), (1811083, 1825939), (1825937, 1840875), (1840871, 1855890), (1855853, 1870954), (1870951, 1886133),
   (1886119, 1901383), (1901377, 1916723), (1916689, 1932118), (1932113, 1947624), (1947619, 1963213), (1963207, 1978884),
   (1978883, 1994644), (1994623, 2010467), (2010451, 2026379), (2026373, 2042385), (2042357, 2058453), (2058443, 2074623),
   (2074609, 2090874), (2090873, 2107223), (2107207, 2123642), (2123617, 2140137), (2140129, 2156735), (2156731, 2173422),
   (2173411, 2190188), (2190173, 2207037), (2207033, 2223983), (2223973, 2241010), (2240977, 2258100), (2258083, 2275293),
   (2275289, 2292587), (2292547, 2309932), (2309927, 2327400), (2327399, 2344960), (2344943, 2362592), (2362589, 2380326),
   (2380303, 2398129), (2398111, 2416026), (2416013, 2434017), (2434013, 2452106), (2452103, 2470286), (2470261, 2488533),
   (2488489, 2506851), (2506843, 2525295), (2525293, 2543836), (2543833, 2562466), (2562463, 2581187), (2581181, 2599996),
   (2599991, 2618898), (2618893, 2637891), (2637799, 2656889), (2656883, 2676064), (2676053, 2695327), (2695313, 2714679),
   (2714659, 2734118), (2734117, 2753668), (2753599, 2773244), (2773237, 2792975), (2792957, 2812788), (2812753, 2832678),
   (2832667, 2852686), (2852677, 2872790), (2872789, 2892996), (2892983, 2913285)]

private def page5 : List (ℕ × ℕ) :=
  [(2913271, 2933668), (2933659, 2954151), (2954137, 2974724), (2974723, 2995405), (2995397, 3016175), (3016171, 3037045),
   (3037031, 3058001), (3057997, 3079064), (3079049, 3100212), (3100199, 3121459), (3121457, 3142814), (3142813, 3164267),
   (3164251, 3185803), (3185797, 3207447), (3207443, 3229191), (3229189, 3251035), (3251023, 3272967), (3272963, 3295006),
   (3294989, 3317131), (3317123, 3339364), (3339353, 3361693), (3361679, 3384118), (3384049, 3406588), (3406573, 3429212),
   (3429203, 3451942), (3451937, 3474776), (3474773, 3497713), (3497671, 3520712), (3520697, 3543839), (3543821, 3567064),
   (3567019, 3590363), (3590347, 3613793), (3613789, 3637337), (3637331, 3660981), (3660961, 3684713), (3684701, 3708556),
   (3708539, 3732497), (3732479, 3756540), (3756527, 3780691), (3780653, 3804920), (3804919, 3829290), (3829289, 3853764),
   (3853763, 3878342), (3878323, 3903006), (3903001, 3927789), (3927769, 3952662), (3952651, 3977649), (3977647, 4002750),
   (4002743, 4027951), (4027927, 4053241), (4053229, 4078649), (4078637, 4104163), (4104131, 4129764), (4129753, 4155492),
   (4155469, 4181315), (4181293, 4207246), (4207243, 4233303), (4233301, 4259468), (4259461, 4285736), (4285693, 4312076),
   (4312073, 4338564), (4338563, 4365162), (4365157, 4391865), (4391857, 4418674)]

private def page6 : List (ℕ × ℕ) :=
  [(4418669, 4445595), (4445593, 4472628), (4472627, 4499772), (4499741, 4526995), (4526983, 4554347), (4554337, 4581811),
   (4581803, 4609388), (4609369, 4637064), (4637041, 4664847), (4664839, 4692756), (4692733, 4720761), (4720741, 4748881),
   (4748867, 4777118), (4777103, 4805466), (4805453, 4833928), (4833911, 4862499), (4862489, 4891189), (4891171, 4919984),
   (4919983, 4948909), (4948901, 4977940), (4977901, 5007054), (5007047, 5036313), (5036309, 5065689), (5065663, 5095157),
   (5095151, 5124759), (5124683, 5154406), (5154389, 5184227), (5184199, 5214152), (5214119, 5244187), (5244179, 5274362),
   (5274359, 5304658), (5304647, 5335062), (5335061, 5365592), (5365559, 5396206), (5396203, 5426967), (5426963, 5457843),
   (5457839, 5488836), (5488831, 5519946), (5519933, 5551165), (5551159, 5582509), (5582503, 5613971), (5613967, 5645553),
   (5645551, 5677255), (5677253, 5709076), (5709073, 5741015), (5740997, 5773058), (5773049, 5805229), (5805227, 5837526),
   (5837521, 5869940), (5869933, 5902472), (5902471, 5935130), (5935129, 5967908), (5967893, 6000793), (6000773, 6033794),
   (6033787, 6066929), (6066889, 6100152), (6100147, 6133531), (6133499, 6167005), (6166999, 6200627), (6200617, 6234367),
   (6234343, 6268215), (6268201, 6302196), (6302171, 6336288), (6336283, 6370523)]

private def page7 : List (ℕ × ℕ) :=
  [(6370519, 6404883), (6404873, 6439360), (6439357, 6473968), (6473963, 6508698), (6508661, 6543520), (6543517, 6578500),
   (6578461, 6613568), (6613567, 6648799), (6648791, 6684148), (6684133, 6719615), (6719593, 6755201), (6755191, 6790924),
   (6790921, 6826780), (6826769, 6862754), (6862753, 6898865), (6898861, 6935099), (6935087, 6971452), (6971441, 7007933),
   (7007909, 7044528), (7044517, 7081264), (7081253, 7118127), (7118123, 7155125), (7155121, 7192251), (7192247, 7229506),
   (7229477, 7266864), (7266859, 7304375), (7304359, 7342004), (7342003, 7379777), (7379759, 7417662), (7417643, 7455676),
   (7455671, 7493834), (7493833, 7532126), (7532089, 7570512), (7570501, 7609055), (7609039, 7647723), (7647701, 7686516),
   (7686449, 7725396), (7725373, 7764451), (7764443, 7803652), (7803643, 7842984), (7842973, 7882446), (7882423, 7922029),
   (7922023, 7961761), (7961743, 8001614), (8001607, 8041611), (8041609, 8081746), (8081737, 8122008), (8122007, 8162411),
   (8162353, 8202891), (8202871, 8243543), (8243537, 8284343), (8284319, 8325260), (8325227, 8366302), (8366287, 8407497),
   (8407471, 8448817), (8448799, 8490280), (8490271, 8531888), (8531881, 8573633), (8573623, 8615511), (8615507, 8657532),
   (8657513, 8699674), (8699659, 8741957), (8741951, 8784386), (8784343, 8826915)]

private def page8 : List (ℕ × ℕ) :=
  [(8826899, 8869608), (8869607, 8912454), (8912447, 8955432), (8955431, 8998554), (8998553, 9041814), (9041797, 9085197),
   (9085171, 9128710), (9128701, 9172379), (9172363, 9216180), (9216161, 9260117), (9260113, 9304209), (9304201, 9348437),
   (9348431, 9392807), (9392777, 9437293), (9437269, 9481925), (9481889, 9526686), (9526679, 9571617), (9571607, 9616686),
   (9616667, 9661888), (9661871, 9707233), (9707227, 9752731), (9752723, 9798369), (9798359, 9844147), (9844129, 9890060),
   (9890057, 9936131), (9936119, 9982336), (9982333, 10028693), (10028677, 10075180), (10075159, 10121806), (10121803, 10168594),
   (10168573, 10215508), (10215503, 10262582), (10262569, 10309792), (10309753, 10357121), (10357117, 10404630), (10404619, 10452277),
   (10452269, 10500073), (10500037, 10547986), (10547981, 10596076), (10596071, 10644312), (10644307, 10692694), (10692683, 10741217),
   (10741193, 10789874), (10789871, 10838698), (10838693, 10887668), (10887649, 10936771), (10936727, 10985997), (10985993, 11035410),
   (11035393, 11084958), (11084951, 11134665), (11134661, 11184523), (11184497, 11234508), (11234507, 11284667), (11284649, 11334958),
   (11334949, 11385407), (11385403, 11436011), (11436001, 11486759), (11486711, 11537619), (11537609, 11588667), (11588657, 11639866),
   (11639851, 11691210), (11691209, 11742719), (11742713, 11794374), (11794361, 11846174)]

private def page9 : List (ℕ × ℕ) :=
  [(11846143, 11898107), (11898101, 11950217), (11950207, 12002475), (12002449, 12054870), (12054851, 12107424), (12107411, 12160137),
   (12160111, 12212990), (12212983, 12266015), (12266003, 12319188), (12319129, 12372468), (12372461, 12425953), (12425951, 12479597),
   (12479587, 12533388), (12533377, 12587332), (12587303, 12641413), (12641411, 12695676), (12695671, 12750091), (12750071, 12804646),
   (12804607, 12859338), (12859331, 12914218), (12914207, 12969250), (12969223, 13024422), (13024409, 13079764), (13079743, 13135255),
   (13135247, 13190916), (13190909, 13246735), (13246729, 13302713), (13302703, 13358844), (13358827, 13415126), (13415119, 13471576),
   (13471561, 13528176), (13528159, 13584933), (13584917, 13641849), (13641847, 13698938), (13698929, 13756180), (13756177, 13813587),
   (13813577, 13871147), (13871141, 13928870), (13928867, 13986756), (13986743, 14044793), (14044777, 14102987), (14102981, 14161352),
   (14161351, 14219883), (14219873, 14278566), (14278549, 14337403), (14337359, 14396375), (14396353, 14455531), (14455501, 14514841),
   (14514839, 14574341), (14574331, 14633995), (14633963, 14693790), (14693779, 14753769), (14753759, 14813912), (14813899, 14874215),
   (14874191, 14934671), (14934649, 14995293), (14995283, 15056091), (15056089, 15117061), (15117043, 15178180), (15178157, 15239458),
   (15239453, 15300919), (15300899, 15362530), (15362521, 15424318), (15424313, 15486275)]

private def page10 : List (ℕ × ℕ) :=
  [(15486259, 15548387), (15548381, 15610675), (15610657, 15673117), (15673103, 15735730), (15735697, 15798490), (15798467, 15861427),
   (15861401, 15924528), (15924511, 15987806), (15987791, 16051253), (16051241, 16114871), (16114867, 16178665), (16178629, 16242595),
   (16242563, 16306698), (16306687, 16370990), (16370969, 16435441), (16435387, 16500028), (16500017, 16564828), (16564747, 16629727),
   (16629721, 16694871), (16694861, 16760181), (16760179, 16777216)]

private def bands := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7 ++ page8 ++ page9 ++ page10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certified_bands : checkBands 50000 bands = true := by decide +kernel

/-- This finite part of the wide-cofactor result has no analytic premise. -/
theorem finite_cofactor {n m : ℕ} (lo : 50000 ≤ n) (hi : n < 16777216) (size : n^2 ≤ m^3) :
    ∃ q, q < n ∧ n+1 < q+m ∧ q.Prime :=
  bands_spec hi size bands 50000 lo certified_bands

/-- Every number with three factors a ≤ b ≤ c, all at least two, satisfies
the singleton gap requirement throughout the range of the reduction. -/
theorem prime_before_three_factors (short : ShortPrimeIntervals) {a b c : ℕ}
    (two : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (cut : 50000 < (a*(b*c)).totient+1) :
    ∃ q, (a*(b*c)).totient+1 < q ∧ q < a*(b*c) ∧ q.Prime := by
  let n := a*(b*c)
  have count : n.totient+(b*c) ≤ n := totient_plus_cofactor two
  have enough : n^2 ≤ (b*c)^3 := cube_of_three_factors ab bc
  change 50000 < n.totient+1 at cut
  change ∃ q, n.totient+1 < q ∧ q < n ∧ q.Prime
  by_cases big : 16777216 ≤ n
  · exact prime_of_wide_cofactor short (n:=n) (m:=b*c) rfl two (by omega)
      (width_for_three_factors big enough)
  have lo : 50000 ≤ n := by have := Nat.totient_le n; omega
  obtain ⟨q, qn, close, prime⟩ := finite_cofactor lo (by omega) enough
  exact ⟨q, by omega, qn, prime⟩

private theorem large_cofactor {n p m : ℕ} (big : 2 ≤ n) (prime : p.Prime)
    (composite : ¬ n.Prime) (product : p*m=n) : 2 ≤ m := by
  by_contra! small
  have choices : m=0 ∨ m=1 := by omega
  rcases choices with z | one
  · rw [z, Nat.mul_zero] at product
    omega
  · rw [one, Nat.mul_one] at product
    exact composite (product ▸ prime)

/-- A violation of the large singleton condition has exactly two prime
factors, counted with multiplicity. Their larger factor is explicitly bounded.
The only analytic input is the displayed published short-interval theorem. -/
theorem failure_is_semiprime (short : ShortPrimeIntervals) {n : ℕ}
    (cut : 50000 < n.totient+1) (composite : ¬ n.Prime)
    (failure : ¬ ∃ q, n.totient+1 < q ∧ q < n ∧ q.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q ∧
      (q : ℝ) ≤ (22/25:ℝ) * Real.sqrt n * Real.log n + 2 := by
  let p := n.minFac
  let m := n / p
  have big : 2 ≤ n := by have := Nat.totient_le n; omega
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have product : p*m=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have mlarge := large_cofactor big prime composite product
  have mdvd : m ∣ n := product ▸ dvd_mul_left m p
  have order : p ≤ m := Nat.minFac_le_of_dvd mlarge mdvd
  by_cases semiprime : m.Prime
  · refine ⟨p, m, prime, semiprime, order, product.symm, ?_⟩
    by_contra! wide
    exact failure (prime_of_wide_cofactor short product prime.two_le (by omega) wide)
  let b := m.minFac
  let c := m / b
  have bprime : b.Prime := Nat.minFac_prime (by omega)
  have bdvd : b ∣ m := Nat.minFac_dvd m
  have prod : b*c=m := Nat.mul_div_cancel' bdvd
  have clarge := large_cofactor mlarge bprime semiprime prod
  have pb : p ≤ b := Nat.minFac_le_of_dvd bprime.two_le (bdvd.trans mdvd)
  have bc : b ≤ c := Nat.minFac_le_of_dvd clarge (prod ▸ dvd_mul_left c b)
  have ident : p*(b*c) = n := by rw [prod, product]
  apply False.elim
  apply failure
  rw [← ident] at cut ⊢
  exact prime_before_three_factors short prime.two_le pb bc cut

theorem odd_singletons_iff_semiprimes (short : ShortPrimeIntervals) :
    (∀ n : ℕ, 50000 < n.totient+1 → Odd n → ¬ n.Prime →
      ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → Odd (p*q) → 50000 < (p*q).totient+1 →
      (q : ℝ) ≤ (22/25:ℝ) * Real.sqrt (p*q : ℕ) * Real.log (p*q : ℕ) + 2 →
      ∃ r, (p*q).totient+1 < r ∧ r < p*q ∧ r.Prime) := by
  constructor
  · intro h p q pp qq _ odd cut _
    apply h _ cut odd
    exact Nat.not_prime_mul pp.ne_one qq.ne_one
  · intro semiprimes n cut odd composite
    by_contra failure
    obtain ⟨p, q, pp, qq, pq, eq, width⟩ := failure_is_semiprime short cut composite failure
    subst n
    exact failure (semiprimes p q pp qq pq odd cut width)

/-- Iterate the RH short-interval theorem to pay for a whole run, with one
unit at each step to keep consecutive primes distinct. -/
theorem primes_in_wide_interval (short : ShortPrimeIntervals) (k : ℕ) {a b : ℕ}
    (start : 3 ≤ a) (ends : a ≤ b)
    (room : (a : ℝ) + (k : ℝ) * (1 + (22/25:ℝ) * Real.sqrt b * Real.log b) ≤ b) :
    Nat.primeCounting a + k ≤ Nat.primeCounting b := by
  let E : ℝ := (22/25:ℝ) * Real.sqrt b * Real.log b
  change (a : ℝ) + (k : ℝ) * (1+E) ≤ b at room
  have bpos : (1:ℝ) ≤ b := by exact_mod_cast (show 1≤b by omega)
  have nonnegative : 0 ≤ E :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg bpos)
  induction k generalizing a with
  | zero => simpa using Nat.monotone_primeCounting ends
  | succ k ih =>
    rw [Nat.cast_succ] at room
    have nonnegRest := mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ 1+E by linarith)
    have next : (a:ℝ)+1 ≤ b := by linarith [show ((k:ℝ)+1)*(1+E) = (k:ℝ)*(1+E)+(1+E) by ring]
    obtain ⟨q, prime, lo, hi⟩ := short ((a:ℝ)+1) (by exact_mod_cast (show 4≤a+1 by omega))
    have monotone : (22/25:ℝ)*Real.sqrt ((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ E := by
      dsimp only [E]
      gcongr
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+1 by omega))
    have qlo : a < q := by exact_mod_cast (show (a:ℝ)+1 ≤ q by exact lo)
    have remaining : (q:ℝ) + (k:ℝ)*(1+E) ≤ b := by
      linarith [show ((k:ℝ)+1)*(1+E) = (k:ℝ)*(1+E)+(1+E) by ring]
    have qhi : q ≤ b := by exact_mod_cast (show (q:ℝ) ≤ b by linarith)
    have tail := ih (a := q) (by omega) qhi remaining
    have inc : Nat.primeCounting a+1 ≤ Nat.primeCounting q := by
      change Nat.count Nat.Prime (a+1)+1 ≤ Nat.count Nat.Prime (q+1)
      have h := Nat.count_monotone Nat.Prime (show a+1≤q by omega)
      rw [Nat.count_succ_eq_succ_count prime]
      omega
    omega

/-- Any failing run beginning at s and ending at t must be dense enough to
overcome the entire RH interval estimate. -/
theorem failure_requires_density (short : ShortPrimeIntervals) {s t k : ℕ} (start : 3 ≤ s.totient+1)
    (ends : s.totient+1 ≤ t) (failure : Nat.primeCounting t < k + Nat.primeCounting (s.totient+1)) :
    (t:ℝ) < (s.totient+1 : ℕ) + (k:ℝ)*(1+(22/25:ℝ)*Real.sqrt t*Real.log t) := by
  by_contra! room
  have h := primes_in_wide_interval short k start ends room
  omega

/-- A counterexample run ending at any t ≥ n must already outnumber the
primes up to its first index n. Every divisor d ≥ 2 of n therefore bounds
the possible length k in terms of its cofactor. -/
theorem cofactor_of_failing_run (short : ShortPrimeIntervals) {n d m t k : ℕ}
    (prod : d*m = n) (hd : 2 ≤ d) (cut : 50000 < n.totient+1) (nt : n ≤ t)
    (failure : Nat.primeCounting t < k + Nat.primeCounting (n.totient+1)) :
    (m:ℝ) < 1 + (k:ℝ)*(1+(22/25:ℝ)*Real.sqrt n*Real.log n) := by
  have charge : n.totient+m ≤ n := prod ▸ totient_plus_cofactor (m:=m) hd
  have nbig : 1 < n := by have := Nat.totient_le n; omega
  have left := Nat.totient_lt n nbig
  have early := (Nat.monotone_primeCounting nt).trans_lt failure
  have price := failure_requires_density short (s:=n) (t:=n) (k:=k) (by omega) (by omega) early
  push_cast at price
  have charge' : (n.totient:ℝ) + (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast charge
  linarith

/-- If the first index is large compared with the run length, a cofactor
with m³ ≥ n² buys enough primes to cover the entire run. -/
theorem width_for_short_run {n m k : ℕ} (big : (12*(k+1))^12 ≤ n) (cube : n^2 ≤ m^3) :
    1 + (k:ℝ)*(1+(22/25:ℝ)*Real.sqrt n*Real.log n) ≤ m := by
  let y := (n:ℝ)^((12:ℝ)⁻¹)
  have npos : 0 < n := (show 0 < (12*(k+1))^12 by positivity).trans_le big
  have pos : 0 < y := Real.rpow_pos_of_pos (by exact_mod_cast npos) _
  have value : y^12 = (n:ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide : (12:ℕ) ≠ 0)
  have ybig : 12*((k:ℝ)+1) ≤ y := by
    by_contra! lt
    have small := pow_lt_pow_left₀ lt pos.le (by decide : (12:ℕ) ≠ 0)
    rw [value] at small
    exact (not_lt_of_ge (show (12*((k:ℝ)+1))^12 ≤ (n:ℝ) by exact_mod_cast big)) small
  have root : Real.sqrt n = y^6 := by
    rw [← value, show y^12 = (y^6)^2 by ring, Real.sqrt_sq (by positivity)]
  have logn : Real.log n ≤ 12*y := by
    rw [← value, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos pos]
  have error : (22/25:ℝ)*Real.sqrt n*Real.log n ≤ 11*y^7 := by
    rw [root]
    calc
      _ ≤ (22/25:ℝ)*y^6*(12*y) := mul_le_mul_of_nonneg_left logn (by positivity)
      _ ≤ 11*y^7 := by nlinarith [show 0 ≤ y^7 by positivity]
  have y1 : 1 ≤ y := by
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have first : 1+(k:ℝ) ≤ y^7 := by
    have h := pow_le_pow_right₀ y1 (by decide : 1 ≤ 7)
    rw [pow_one] at h
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have scale : 1+11*(k:ℝ) ≤ y := by
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have sufficient : y^8 ≤ (m:ℝ) := by
    by_contra! lt
    have h := pow_lt_pow_left₀ lt (by positivity) (by decide : (3:ℕ) ≠ 0)
    have eq : (y^8)^3 = (n:ℝ)^2 := by rw [← value]; ring
    rw [eq] at h
    exact (not_lt_of_ge (by exact_mod_cast cube)) h
  calc
    _ ≤ (1+(k:ℝ)) + (k:ℝ)*(11*y^7) := by
      linarith [mul_le_mul_of_nonneg_left error (show 0 ≤ (k:ℝ) by positivity)]
    _ ≤ (1+11*(k:ℝ))*y^7 := by linarith
    _ ≤ y*y^7 := mul_le_mul_of_nonneg_right scale (by positivity)
    _ = y^8 := by ring
    _ ≤ _ := sufficient

/-- Even indices and indices with three or more prime factors cannot occur
anywhere in a failure of fixed length once the starting index is large enough. -/
theorem factorization_in_short_run (short : ShortPrimeIntervals) {n t k : ℕ}
    (cut : 50000 < n.totient+1) (nt : n ≤ t) (composite : ¬ n.Prime)
    (big : (12*(k+1))^12 ≤ n)
    (failure : Nat.primeCounting t < k + Nat.primeCounting (n.totient+1)) :
    Odd n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q ∧
      (q:ℝ) < 1+(k:ℝ)*(1+(22/25:ℝ)*Real.sqrt n*Real.log n) := by
  have nlarge : 50000 ≤ n := by have := Nat.totient_le n; omega
  have deny {d m : ℕ} (prod : d*m = n) (hd : 2 ≤ d) (cube : n^2 ≤ m^3) : False :=
    (not_lt_of_ge (width_for_short_run big cube)) (cofactor_of_failing_run short prod hd cut nt failure)
  constructor
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | odd
    · have prod : 2*m=n := by omega
      have four : 4 ≤ m := by omega
      apply False.elim
      apply deny prod (by decide)
      calc
        n^2 = 4*m^2 := by rw [← prod]; ring
        _ ≤ m*m^2 := Nat.mul_le_mul_right _ four
        _ = m^3 := by ring
    · exact odd
  let p := n.minFac
  let m := n / p
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have product : p*m=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have mlarge := large_cofactor (by omega) prime composite product
  have mdvd : m ∣ n := product ▸ dvd_mul_left m p
  have order : p ≤ m := Nat.minFac_le_of_dvd mlarge mdvd
  refine ⟨p, m, prime, ?_, order, product.symm, cofactor_of_failing_run short product prime.two_le cut nt failure⟩
  by_contra semi
  let b := m.minFac
  let c := m / b
  have bprime : b.Prime := Nat.minFac_prime (by omega)
  have bdvd : b ∣ m := Nat.minFac_dvd m
  have prod : b*c=m := Nat.mul_div_cancel' bdvd
  have clarge := large_cofactor mlarge bprime semi prod
  have pb : p ≤ b := Nat.minFac_le_of_dvd bprime.two_le (bdvd.trans mdvd)
  have bc : b ≤ c := Nat.minFac_le_of_dvd clarge (prod ▸ dvd_mul_left c b)
  have ident : p*(b*c)=n := by rw [prod, product]
  apply deny ident prime.two_le
  rw [← ident]
  exact cube_of_three_factors pb bc

/-- For a run of k composite indices satisfying s ≥ (12(k+1))¹²,
a violation forces every member to be an odd product of two balanced primes. -/
theorem all_members_of_short_failing_run (short : ShortPrimeIntervals) {C : Finset ℕ} {s t : ℕ}
    (first : s ∈ C) (bounds : C ⊆ Icc s t) (cut : 50000 < s.totient+1)
    (composite : ∀ n ∈ C, ¬n.Prime) (mono : MonotoneOn Nat.totient (C : Set ℕ))
    (big : (12*(C.card+1))^12 ≤ s)
    (failure : Nat.primeCounting t < C.card + Nat.primeCounting (s.totient+1)) :
    ∀ n ∈ C, Odd n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q ∧
      (q:ℝ) < 1+(C.card:ℝ)*(1+(22/25:ℝ)*Real.sqrt n*Real.log n) := by
  intro n hn
  obtain ⟨sn, nt⟩ := mem_Icc.mp (bounds hn)
  have phi := mono first hn sn
  have price := Nat.monotone_primeCounting (Nat.add_le_add_right phi 1)
  exact factorization_in_short_run short (by omega) nt (composite n hn) (big.trans sn) (by omega)

/-- The two open halves of Oppermann's conjecture. -/
def TwoSidedOppermann : Prop := ∀ a : ℕ, 2 ≤ a →
  (∃ r, a*(a-1) < r ∧ r < a^2 ∧ r.Prime) ∧
  (∃ r, a^2 < r ∧ r < a*(a+1) ∧ r.Prime)

/-- Any interval ending at n with length at least twice the integer square
root of n contains one entire Oppermann interval. -/
theorem prime_of_oppermann_width (op : TwoSidedOppermann) {L n : ℕ}
    (large : 4 ≤ n) (room : L+2*n.sqrt ≤ n) : ∃ r, L < r ∧ r < n ∧ r.Prime := by
  let a := n.sqrt
  have a2 : 2 ≤ a := Nat.le_sqrt'.mpr (by omega)
  have sq : a^2 ≤ n := Nat.sqrt_le' n
  have top : n ≤ a^2+2*a := by
    simpa [a, pow_two, two_mul, Nat.add_assoc] using Nat.sqrt_le_add n
  have lower : a*(a-1)+a = a^2 := by
    calc
      _ = a*((a-1)+1) := by ring
      _ = a^2 := by rw [Nat.sub_add_cancel (by omega : 1≤a)]; ring
  have middle : a*(a+1) = a^2+a := by ring
  change L+2*a ≤ n at room
  rcases op a a2 with ⟨⟨u, ul, uh, up⟩, ⟨v, vl, vh, vp⟩⟩
  by_cases early : n ≤ a*(a+1)
  · exact ⟨u, by omega, by omega, up⟩
  · exact ⟨v, by omega, by omega, vp⟩

/-- At a product of distinct odd primes the totient leaves room for a full
Oppermann interval. The midpoint of p and q is an integer above √(p q). -/
theorem distinct_semiprime_oppermann (op : TwoSidedOppermann) {p q : ℕ}
    (pp : p.Prime) (qq : q.Prime) (lt : p < q) (odd : Odd (p*q)) :
    ∃ r, (p*q).totient+1 < r ∧ r < p*q ∧ r.Prime := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := Nat.odd_mul.mp odd
  have xy : x < y := by omega
  have he : y = x + (y-x-1) + 1 := by omega
  obtain ⟨e, he⟩ : ∃ e, y=x+e+1 := ⟨_, he⟩
  have mid : p*q < (x+y+1)^2 := by
    rw [hx, hy, he]
    nlinarith [show 0 ≤ e^2 by positivity]
  have gap := Nat.sqrt_lt'.mpr mid
  have tot : (p*q).totient+p+q = p*q+1 := by
    rw [Nat.totient_mul ((Nat.coprime_primes pp qq).mpr lt.ne), Nat.totient_prime pp,
      Nat.totient_prime qq, hx, hy, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  exact prime_of_oppermann_width op (by nlinarith [pp.two_le, qq.two_le, Nat.mul_le_mul pp.two_le qq.two_le]) (by omega)

/-- Given RH's short-interval bound and classical Oppermann, the odd
singleton requirement is exactly the shifted lower half at prime squares
whose left endpoint φ(p²)+1 is itself prime. -/
theorem odd_singletons_iff_exceptional_squares (short : ShortPrimeIntervals) (op : TwoSidedOppermann) :
    (∀ n : ℕ, 50000 < n.totient+1 → Odd n → ¬ n.Prime →
      ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime) ↔
    (∀ p : ℕ, p.Prime → Odd p → 50000 < p*(p-1)+1 → (p*(p-1)+1).Prime →
      ∃ r, p*(p-1)+1 < r ∧ r < p^2 ∧ r.Prime) := by
  have square {p : ℕ} (hp : p.Prime) : (p*p).totient = p*(p-1) := by
    simpa [pow_two] using Nat.totient_prime_pow_succ hp 1
  constructor
  · intro singles p prime odd cut _
    simpa [square prime, pow_two] using singles (p*p) (by rwa [square prime])
      (Nat.odd_mul.mpr ⟨odd, odd⟩) (Nat.not_prime_mul prime.ne_one prime.ne_one)
  · intro extra
    apply (odd_singletons_iff_semiprimes short).mpr
    intro p q pp qq le odd cut _
    rcases le.eq_or_lt with eq | lt
    · subst q
      rw [square pp] at cut ⊢
      by_cases boundary : (p*(p-1)+1).Prime
      · simpa [pow_two] using extra p pp (Nat.odd_mul.mp odd).1 cut boundary
      obtain ⟨r, lo, hi, prime⟩ := (op p pp.two_le).1
      have ne : r ≠ p*(p-1)+1 := fun eq => boundary (eq ▸ prime)
      exact ⟨r, by omega, by simpa [pow_two] using hi, prime⟩
    · exact distinct_semiprime_oppermann op pp qq lt odd

end A365339PrimeIntervals

#print axioms A365339PrimeIntervals.odd_singletons_iff_semiprimes
#print axioms A365339PrimeIntervals.cofactor_of_failing_run

#print axioms A365339PrimeIntervals.all_members_of_short_failing_run

#print axioms A365339PrimeIntervals.odd_singletons_iff_exceptional_squares
