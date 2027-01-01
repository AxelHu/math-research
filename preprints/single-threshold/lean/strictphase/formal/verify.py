"""Verify the arithmetic strict-level and spatial limits of volume D.
Default: isolated build and kernel replay of the entire local closure.
Optional cache folders only supply objects with both SHA-256 pins.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PIN = "718c7450b1c71325da75f55ed386fa8d35541c4d"
BASE = {
    "BarrierKernel": (
        "a0d5bcec673379e5b3293cbe2b8527e677ae3b5ee4823d03104e6fc12cade86a",
        "8186ca7fcbf3ac5ec3df65ebb9d059d8ef78007fb76c9ea304256c697282dad9"),
    "PoissonSeries": (
        "418524424aa88c06f2ae79a29a0e4a70dbdeaf11fc0fe12944d75e12d4217dc1",
        "4438c2165c2a48cbb9a0a54fa0b9c5deabbe9e9571a4553333f27e8af8ded2cc"),
    "BarrierExponential": (
        "ae783ad2f26fb5176410ddbcaa24b33a82e3b28d6967e2c63351cb340c126864",
        "6c86f6fe64057994f956aff92deb7544aa7d360e2ea9af3100bda2b9290d7aec"),
    "CorrectedWalk": (
        "bcb040644a54b5c04bb700767b620c0b30f7cfa6be0e6bec165a317feecc7bda",
        "37d3e64760455a6331a9098694896b91af948b86dc652f839a3e3e33ffdd5d4c"),
    "VarianceClock": (
        "7fa0a0e1dc7882aa92da188fe10c1e7a13c99acea9c82215581d5c6370461a27",
        "584a9b3c3124660d6ef8d029bd6b1aa669bf8189f3b7f828635a436801217fa2"),
    "ProjectiveLift": (
        "c11633729e9446928fd2257e44753e7af7f7f33c231b1ce5e895cb5ed1b9becd",
        "24fc0f4e547c2e659c748991fe8258f5ff963b83bddc3f65e8b5be36ef50d9b8"),
    "MomentCorrections": (
        "a0dea1fd12e68a2280a1e48f0711201401934d49e6943808db0cf240719aad22",
        "90649bbf4d8c9d84441f7b095fa81c0a82db98b1c7e389bf535d15183abdfb07"),
    "BarrierPotential": (
        "d72b925a518dcdc161e95f890220248dfc523fc93edb20b8790276889cfe6600",
        "97240b7c4b81eb4be3745753e2c7daa0ec4d479cb92db8179891922847f22283"),
    "BlockVariance": (
        "d4b4e513200e4a0c03bf4e4c045bd2a835b32846dee886e8b48affd077163b12",
        "28cdd954f4db184bbee78ab971ddbb945ed4f80309c3a01c546ef98fe88ad2fb"),
    "StartingHeight": (
        "571cd6b80b0bd8e795e9dce37df8d675c9f36a4d776dc8c416263e627e4cc170",
        "479ed1f5fdc6c4edce88597434dd7655f3dc0233c869d64a8d3820d2be57dd72"),
    "Occupation": (
        "b4863bc597635541932270d65ff42feed7a3a9fc09aa2d27d0893396fe067875",
        "17d523cbdcc4fd06152538080ee00c6a841fd62df934ba07ba759d966222bec6"),
    "SurvivalPotential": (
        "afd4f083c8cc40cdb324f3822856ff7ef4660f4bdab09cd965a3b1c69e08ab14",
        "064cb27867f283ccbc0655f1b0ae5a4b7ea104cd89ce994a9d6f45462e5c5379"),
    "SurvivalEstimate": (
        "7ba8e4941f3e0a57d51732b3385afe0627e7d550795e425ce4f0dcf09812ddf1",
        "eb42961a97981c76f22d1a3ebe602890046dbd15a81d312f5c0b5889e0e93917"),
    "PrefixCover": (
        "1e79297090845447b923c9415e62b14c8d23e74fffd0ed638ad112095139adcb",
        "10547f22da01e23382fbb6c5279b1a434056156575202e828db2881453c44383"),
    "MutualCover": (
        "a94a3bf7ec2e1e3f721a1f24740c1c176d04085336c0688070049d8fe2716b93",
        "b2e5018ea9ec5e04f03640df828498201ca728785533ffa117f6568a391d3187"),
    "SingularTransport": (
        "2025717fda922634c2225c48513f957062a30ba3f8d7981eb4057353a0a4e651",
        "e0a52b10cf1843200119a3bd9375fa44d99cc8acded3cd4d688ad46cbd9fa1a5"),
    "LetterWalk": (
        "9f97e3535eda0579b1f18f604149eea7540def6e64f279a8efff460439688c91",
        "54a60004b26aa78ad28e1a5f8f6c1644b4c4b5976d80b309ab4600ff92fa1e18"),
    "LetterImages": (
        "53faa194f1d99022540a495a262331a868598c62cd1db4787bd548372c715c69",
        "b141f341073f0923a18bc8dd57aa7c6f497903304ca23c3939e167fe6d8c59ef"),
    "AffineSingular": (
        "be4901e544807ddddd308bd5b05060d419cce76193cd2b2cf16adfbc26c41412",
        "494b894d695f7998a2dca5887400e93f35ccd200a8d0519a85d6cf5d0987f4d2"),
    "ProjectedFamily": (
        "803f4eaebbae2ed0c216e15fbce4f958b9a034ba047f22a7f06b24cdf21e8f6c",
        "b793830e9a55e99a2d3fd5456d0ff327a408c47e06b8d63c48bcc84cbb2e3ddc"),
    "ProjectedSingular": (
        "53f99f875475afd63ec85d77b62143215724a664616c31d2a368bad3627ff72a",
        "df1b69901feff583d1f21dc3695d3d1aa576cebbe41ed4a312ce010478212b62"),
    "ProjectionDecay": (
        "0d5dc12a66464d0c5ae6dced577970536d5d6a0ce89bc4b393fea4a9408bee16",
        "dcda71a3b5145d78406747cdd0b8957cca3510e0fe1de4aa25405f512317a926"),
    "IndependentLetter": (
        "5a8cfd01915b10bffc818c1ab2c61fe5d3585cf6d24a2c1b24a8be0c46ba6a21",
        "9e758815d7da42a4ee8be07a52c0b103bfb794573214dd28c88d698e1d0a859e"),
    "CodedStationary": (
        "b6d83701ceca9be7554a2c8527b3b467537231628b781e0f287a5dd6a84c420d",
        "03e0c1716aa3f2fe99b3e8de06abda8814160c13bf591d9b420fa2a453d2f8dc"),
    "CodedSeries": (
        "9b601770dad503d718198ad58be0b1574bf228e105174e63334df7a24f8d8fb6",
        "d3c5da3a1ac7a29e11c719956dae4dab259c7d69671dd943c2b6a44acd1f41d7"),
    "AffineSeries": (
        "011c26ec8cedce6eb15e8de43db17303f4a99873cb575fcf572f2fadaea30f3c",
        "d46f3eee0ebc26af092a193bbdbb33acbb4b795e3361821f954d095083fbc27d"),
    "ProjectedSeries": (
        "43a8c9a078a20b33efc5690018c2f263deab8fcf26ad87a84ff1bb221071c7e7",
        "881ea3607704f2ee6eacad964ea2a9356369e8453cd66f8273d01c8c2da5d065"),
    "CouplingDecay": (
        "63a388e15ef8bfcb7f820b3c0ccf1d457509e93054abadf424dc56cb8f424569",
        "7c3fa4628ee215ff58992f863121e40cfdaae7e27d60fe1424d3e0cf98439e2d"),
    "CouplingLimit": (
        "7210360e6f7fb655247bff4ecd3164912d30ae77c296dccabfa279ff4f7bc925",
        "09e3a4c364b606bcd3df6eb09117b6970d9096fcb991751916b5dedf250f8503"),
    "CouplingPoisson": (
        "299c9f110f31339f5996f8419c6fa7c76e5f357f1689b82af2bb3d4f2dff5deb",
        "642dc4a6d38dc4b6aa91bde8ae73bf99692148b1f25a4d4306cd0a07b55f8c91"),
    "CriticalRate": (
        "e021c0f74b4cf85805706d65d039ee6f1d4c378fb1f7a29bee0e4f95e2cc7123",
        "4d2afbb1d317bc12e237dfa15bc3f308d38dbfcf88055a2a181eaf6b6c897e2a"),
    "MomentContinuity": (
        "83580080f4043bad3c01e067002217a67fba0d50f4fcf3f10034440e281d4ff9",
        "3047a5712e6cf28a4f1fbfbb484264a2de8d637c5a0642785e62f9d94489ddd8"),
    "Annulus": (
        "fed54fa74a1ccc42a1cd6318a14963638513f15944bd548d8f9fd572ef8731f3",
        "ec6b0bd9153cfbab89ef590fc9172ff34ed4e651f01ac26a31e072ca79174cd4"),
    "MinimumSequence": (
        "9dd83fd14311a56dbc4c6930e54da19dde6850fdef3d8cf8876f69ac5abd23eb",
        "46ba425d97dcd361f7bd62adfc9f0ca1c0636881090e65596c37c481ed35a2da"),
    "ZeroOrbit": (
        "6d06fa52e47e4c340d289d1ff1a821c97fafcf8a71fcf2a9d19b25eae13a2b18",
        "9e36d70fe12159d1c235f72890acc0b44d60d4d7dc18f54d50a0f546aaf182f2"),
    "FiniteArrangement": (
        "2108b04c1f3f52850ca161e5b6c8b49ceb454dcc698dabb19691e0184845e749",
        "fb3ea6809d6bf6932ef5f2d9fec6fa1f121b64211cdbadfd4ad18954c86d74fe"),
    "OrbitAvoidance": (
        "116bcec86bdfc8b8183104a64bc227f476814ff1558a70250c3fc1b696aa0d00",
        "0ef7a7ec0624683b986e3ef0f3c16d119bf256fcea4c1dcf983bfce30724d8ab"),
    "AffineLevels": (
        "59f157ab79eb186efcbb3f0771d1bdf0bae4dbd4ce018b79442a31be7cfc8278",
        "ea8a365e037838770a3981759ad78c6a829b8fa710649ba0c099268ca907592f"),
    "RankOneLimit": (
        "6aab1e0e50fb7598c9bd3038216c4592d180ba1243f43e6e068b2776b7454fbe",
        "d0c61c7c43ab435e0df7b8f271d3ea016e063b53094057c69f77302648671e7d"),
    "NoAnnulus": (
        "cefa530044f483dec516e4899459068629f817654a15d2ed58aeb9f8d9231234",
        "8aca2bdfe60607d0b7e1dac5cf64ef5fa6ff6c54997993d1cc6cfcab9c5522cb"),
    "GeometricVariance": (
        "316e2a4236ce5b15eb70bfc9f8c549b3f7ba83c8bebf97283dbad7f435b6ca05",
        "bac0fa89e102720033ca958252d60b88030ed8f775c9e9b6816847c01e66346c"),
    "IrreducibleProjection": (
        "74b3efd2800884cf4dc02a638a3701c14e22c631dd5b97f29b31cc398e11e607",
        "567bd0edfbe16bef52bf2e3e5cc55bb151e4f6e43d3042b247c8cd33f5885bfd"),
    "RowWalk.Compound": (
        "5a7498e6ab2d77a69947b674395d53a43d3d269dbc5c1a6d2a851104c6c84528",
        "275f19099f1357d33a604b6a0cca054accd26e3a48e7accddd707831fb9d2814"),
    "RowWalk.Frames": (
        "43707cfbf00815df0e8528b330ab98860d2675bde6bc07915807c0f941951e7e",
        "2f679efc1e04ae66dd76595b2d420a7ae25f35e7aad2478dda653daf62c9af62"),
    "RowWalk.Angles": (
        "7fbfde381bdec91280aec6218d686169461127cb72c79395c80b89e139aac3e1",
        "4b1d7570f6c26610ed20907d894ee6c08c9627e56ba8f7e12fcaf5dac9eedc4e"),
    "RowWalk.Average": (
        "6eff21345449925055455ee40ea4aea6e033e0833fd542130acaa1c82af3e52d",
        "0a858f8fa06b8bfd0abba64b5fb4070c3c0c07cad6fa9f29bd092a9e64e79395"),
    "RowWalk.Tests": (
        "8b976667e7dcac35bee5491f19bc82b4af2ea91f8f9515a31a5a8a6a9b7ae97b",
        "6fc8a437f1d3b427ef97d5386097769ecbda5352fa4fb3dbe35e770dba85c00a"),
    "RowWalk.Coupling": (
        "9a6124e0182dbfee8e72d345d42af21dae02cb091ae6054093f5f33c61b25123",
        "3d0e38a0f10a0e662378291f860aa382b5dbe07fe855065334a0f379c0f7e95a"),
    "RowWalk.Loss": (
        "dd580e86a1215daebf045d84590775f8c0924423997efc5b92b9b27a1f3b0770",
        "0c901d3f5267efc02d411b01dfcae616a62b1a13a5391afd498efc2e323d4f7f"),
    "RowWalk.Heights": (
        "098ab49da5287f6a5b595c2a02f6afb01ec7713b27039308718ce5dc1239d4f7",
        "52ae235f968759327b88efd2617ade2f812fca1ed678510f2912d9f9f24eb6d3"),
    "RowWalk.Directions": (
        "97f37bea5845a0203c2cda518c38696cefca134b7186accb97d0c96207cce376",
        "7c41a5c08c7a83d15a5d1f55239bee0375c75eef53701ab248c54d27e5f7cf73"),
    "RowWalk.Transpose": (
        "9571b870e7541153d45ebad42301ad01cb52f80ab308a0be580ae2c7afe58671",
        "afa7b944e391e912faadf558885bb25601dce98b282322452a0a3a2235136f42"),
    "RowWalk.ProjectionLaw": (
        "954ab8bc054a0031ea5a6a4d0f7d32a3126036c76e143d46dcae6aad615b1fad",
        "51a5176afb83b6aba2d5c08eef46362f72f9183a9755d32d037e7604e4bdab4a"),
    "Escape.Stationary": (
        "1608e7c4242d1fd3b2bca0ac694f9d5f66b13c3a6388829f5a3c02803810ff8b",
        "66654303c05d72c8e203ee3a9263135f9d04cd9c0f07f6d73ee0839f08f8dcde"),
    "Escape.Thin": (
        "be2d1c5284942b00dc72d0f72eecc3dce3fb31bafacd5c4e2234f1e33f4d8f4c",
        "58fde98763fdc0e395f5418fd0479354782149a44b80b44573239632a9eab8c0"),
    "Escape.Harmonic": (
        "b40e9be6b7aa86ee5dfb2871b84269650a7cda3d314b0ec102e6cd5113208d95",
        "dc29361c9be471edf55f10837a817f1dc8dafb86d58066447818c8c9eaa9fa9a"),
    "Escape.Height": (
        "91cf7743cb74e3a3610412c3059208c8b6afe3cb196461b74b680a740abc1c97",
        "acf92d8baf505c373940c5614690cb6491a520c9bb994add1712eff8e43d2172"),
    "Escape.Remaining": (
        "3b62fbfefa2856a67181f5086b4bdbfe7a1131061637dddac91b8959fa4d34d3",
        "9d476d6801556fe029e5e217ee0efc11023a33a72e303c333f1f145598146fdc"),
    "Escape.Conditioning": (
        "0e3cd1b0a70b8cf5523fb4b205dc2ddc350aaa5c7af2904f0cda4e2226b07633",
        "71066ffe15dff6d44a0e7d917cff36aad111de88bec52b89313e2e2c5a39be37"),
    "Escape.Menu": (
        "813a4928a7f1f4e2404751ca91189a9c0c5d1af31a34817bc0b88ee81aaeb12b",
        "0b0d60bc226b9cf5ab935bf69a04c5aa278c0982f220e93b999ce695fc856873"),
    "Escape.Criterion": (
        "8429b523227be92e7dc596853012fff4d25cd20a987a314921c23628aa8d244b",
        "f3d11a7a61c7166c3104da486991874dbaa028b0be65f7479f3bdfd3e0a6732a"),
    "Escape.Recurrence": (
        "9ba3085964c7d814d674fe2275daf9ddfbbe9f7e3a5d1501f896397773e2c4bb",
        "3d93f2dffa0b7b43d983d87b5aec1655772d1d01d53ac841b135a5030f822a3d"),
    "Escape.Eigenline": (
        "2714ec73b195c64bac648c7757e044bdf53524b9cb0bd1433b1937c982b54969",
        "1ff7038898f435a5f23e0c34297b114753cd31b1e82e24c1a8bd1243143c5c38"),
    "Escape.Projections": (
        "2d4fb8eeef041d540190ee9e82cea2597862dc319c0029ff8379b21c7ee95d99",
        "56b40c0195ae0eedeaba5e51ee127ed9d2110c34738fb32cc0dd3dfc9831f843"),
    "Escape.PathLaw": (
        "e72e6ffc7c414f5dd6529acf33392b4828020cfcd0680b00f4e6f9569a34d9fc",
        "710852ebba2811d71d2df335acb6f4c1eb2c2ad9c773a95a329dd29555af76da"),
    "Heights.Potential": (
        "de122c3d5a5e9e2e80c7c6efd0c5bc7653a78e89e8c0d23f4906e9e0df300d73",
        "0155a649bce5ab0ecb8d5416f50e5ded03e45af2e0906d518adb1995224facaa"),
    "Heights.Transfer": (
        "3f8c2f0ac2689fe69142733e9b5beb99ac3547f6e150b2fdb90665846455bf77",
        "1da63fce472f06413b9c12e14e1ae3e8812d84d98e7027bf2e18a9042e1b9c7d"),
    "Heights.Laws": (
        "609ec94deeb9f5cf456f6bdcb05ad81f9888153a6f06922d0d7a4a52503c934a",
        "f34497d73cbd25e085d1a8040bf3993c17c4a51eaf5eb419c4276a947b9a3bfa"),
    "Heights.Cover": (
        "69201ba85a63ea43e8d6b87cc5515899ed0434c94303dd0b7b1a8d69248e367b",
        "c6a936f5cda568446c99da6eaf1bc7b4a64c959f31174df5b4ecf2a2296cfecd"),
    "Heights.Comparison": (
        "6908c021d8b5c2e684afba650711ad1654cfd80c028d48734ebf0df6493cd801",
        "e6c8100df5f19d0ddfed639af967ee6ace6428b8f13225523898d440c46dc2be"),
    "Heights.Addresses": (
        "2b422fdfdb07aa5276d2584e0673eab1a84bece8df2c34b24ff71182fc3a3ab0",
        "3923408a4e608b1d4c1fd19e4f0ce8017cec9b3ffea7d83b6de57181efcfc4de"),
    "Heights.Energy": (
        "b3360ee971612cb47e12467b31484fcddf0d77d3f278ad287620f1a85888b538",
        "a62d92df6feff36839150a98ad109671833f3adbe9fa0ac92a469cb96e06ee2c"),
    "Heights.Clock": (
        "e306a0ce1d89e7505fb04da67a8f210ebed17daa3bc674162902d190355f2128",
        "36cbe237e324431d8462df8cdf412ac1256a884c127e0402f2b1661c7106ab5e"),
    "Heights.Rows": (
        "fb17aacde3d321e4712092dc62c587412aa7c33aca8f9c58d7e9e5014f05192a",
        "813dbac4798b9e569749068d5213643c6fd85d2fcc583c082cfe85988f37f450"),
    "Heights.Positions": (
        "4e1e6782b5d5b756029544cc260cf0716d80aa2917e72593492cca6b2e00a11b",
        "976eeb4d0d0b81e3ee00b6e8284834c207c13e0b31cecb5639dab37be918b207"),
    "Heights.Application": (
        "f83553cca7defce84bbb16b97af74f96bb658f8ab910304595e677d41d91a0a9",
        "1da90b5cb2cd35826b3833d2d4932e67e0c772eed0e1347d477391072cba5025"),
    "Slices.Coding": (
        "5d6fdbcfb8792bd0645afb674400360fe2b1e7d9ff47b6b23835e88b3f5e87f4",
        "ac5b14e016f235cc4d7a9cf803745eaf8e4225b3b1ee05b24f331f9d1be26ad1"),
    "Slices.Prefixes": (
        "fd2885006df3b24a21e22ff6f90462edd789e0da27951234cf2cf54e2ed1c9a7",
        "81905a6d4d1499a67320287f9d87a490d221ff7f3d449d9830097a47e7f6205b"),
    "Slices.Translations": (
        "41da83018e589ae23f720199943c33c28c8f01f59a48cfd56cd85f26f1d919a1",
        "a61033753c010537da04aa07ae4bb93c5dc95c8d69c4f7c05c952481418a38f9"),
    "Slices.Pairs": (
        "ac355731e4e39d447a4871c9715c270a5ef1163152af74b06dc7881de93db2c5",
        "e75ca0f239096187ddda7a33c249e266c6d85a8c8d09d29fa0ff29dabb5900d2"),
    "Slices.Balls": (
        "fccc7cc85725f4bdc433bbf388cd6cd93eedb63f4fee90be3ed56839ae0fe0b5",
        "4104f730f1fc960e4c5f0cd913f5abef1e93704af7fa68f6dc1a9d513c9bd8f1"),
    "Slices.Differentiation": (
        "4171b4d3f39974431dad62b8bf99f4227433e7f924ecd205f01b18f23f7c717a",
        "45128c9271014909fbea03cb1798467ae8956195ec24e2eff98d04a8887a12cc"),
    "Slices.Estimate": (
        "89cc01c4d7c33d894971f2384b8909510fa50386afcd4cd59ccea7da66b7744a",
        "dd85d20570a61110e1433cfc2e11d9c774dc06caf27a2e076dd3a9f5f2d01bcb"),
    "Slices.Parameters": (
        "17e719837a390f112509b53c609645f0e90024c197823ac3a7b2c3cc420632cf",
        "09dac7d8c57fc016fdc64d6173a168eb761333158a9884c03367187ce4385b63"),
    "Slices.Layers": (
        "8c446eecd79caf40b3182f74b0f8adb8044368c9ccf11cb436f0bff9833c3c8f",
        "e9a9fd3ccdd2dae0f1c5f1b641fc63b90ecd948cc4eb3c6a8ad6dbfe405caede"),
    "Slices.Application": (
        "523acf9b647b33099dee86aa029005438192d8493c84e969934a0a0f4d6f5724",
        "f63e0b989b9659be2ddb382913f367b92eb3dcd518994255f9648a1a77c92cc5"),
    "Recovery.Profile": (
        "eb59b7be2e574fa72bfe147d159306d225b644f1ed344d937b65b8694d68bf81",
        "f19a9a7d737668bfa141c9cf09aead85f8c6fc41e992ea49e9cf7aee6fd01ff6"),
    "Recovery.Truncate": (
        "e469c03cd3016c2f82448fc19981f43b830c58880d2835bfc03d4cce3761e967",
        "27a8e5889510fc4eaeeeb53e9dbd97b490d237a80bbb0d6b8128a5c898b0fe94"),
    "Recovery.Logarithmic": (
        "42905ded4589824763848aba192cf36414b105479635dc4452a82c29db507dcc",
        "004cc4daed7a6d34f5450549c1ab9ab5dbfa383ff14cb1c1bcaedd9ab22129e3"),
    "Recovery.Powers": (
        "210501673ba76ed035535ef41cad3af61e99121a6c54fea3388d9a99e3531575",
        "f5a530f4e8454ec14e5183eb3e5f358c4aa88d7570d9998b0ed33c42a5cb3996"),
    "Recovery.Increment": (
        "5b5e73e8c995613b9b37b28d1aa96c0425fe4325d0ddfd03a14442ea1f68fc5c",
        "0516d03cb884d333cda976aa1d78e81e57b5efa8629d6be3035cc08eba71c5da"),
    "Recovery.Summation": (
        "813cd7eaccd00247e866931ff56996e9212a383c0af8cc95072f9ea386c41deb",
        "bd802bfa820937bea8b41de64b55bc90dd52093be129eeb38af4dc454dace3c8"),
    "Recovery.Integrability": (
        "9cda6b33453011ce9cb7b30df320f133855516a35267433f5daa89caa48e91cc",
        "cd639c045291cc58a50d1569f1f763f2b7ea0d293813e15cae76702a434ad46e"),
    "Recovery.Fractional": (
        "4dc341714409d9c26094d8d38b842d5a0a599acc8d84c3fe98e9744b6f43a52e",
        "5ca4d6434314bc25fc49b019809c495c7bf4b989fdf1fd8361ae19f07f732eb3"),
    "Recovery.Tests": (
        "65bb0d0a4baa3379f31bb972eaf7c28cb247ca89b4e4ce0e87a079857fb35ce2",
        "f164215f8af9357cfd03ff2904bdfa2160acc910a7417f316d0b4dd671d1f45f"),
    "Recovery.Weak": (
        "04fc8ea4375b8657c2b5b1560049ed6edafcb478afe0f33cf9a4068f782ffc32",
        "b235abd4637bfe2ee3604e667415b6f346114fd47e2c7b5bb23ebbe13e132493"),
    "Recovery.Application": (
        "0df50e4ce412a0e27f85b80d3b7fbc7a4cbac71b5402142e6b9ecc15a1c1f3e4",
        "946ac9980967f6decaabc595928a773a5bf6aee6c222f8d90c1ed3d2475b025c"),
    "BranchLaw.Potential": (
        "b360c336e864d2243502fab58e340d83a95e39dbe598fa2a5813b12cf80cee13",
        "3fd753d247934b94be5d855d3612c1594d00beb6d900365271a6b4d7acc507d0"),
    "BranchLaw.Heights": (
        "2da5c6b8fe3a840f4ceef17ed95290fea9bb97cc6ff97b80e5b859d3781cbfa5",
        "883fc4314b2a4ba72c648d718b5329ac99a6f9401d48b4cafb5c6f909562ff5c"),
    "BranchLaw.Density": (
        "19b3f6fd6cb66fac922e2dbca5e100ad2f51f0a9a54a62b2b9dab34827873613",
        "e2a1e783bc054c958c99ffc423b9cf33e9abd4582101baf6dbdc611f47bf5153"),
    "BranchLaw.Balance": (
        "0cb74e0016b815fc2bdf7b0264d6789859b0b822d0fa0c3d38c12c26cf14431b",
        "fabbf20605263037462e83dd2d3ac1bbeafcfc519bef3e8ecac92c3d44fbb2cf"),
    "BranchLaw.Model": (
        "8e9cf7583755bff2a908801b6550d42a992f3e4f547d645ec6eb3c5fa81a84a3",
        "3304fd557db6fbf777f381f070513fb5e8e4c116d3e10a6f46e08c70ac2c7636"),
    "BranchLaw.Words": (
        "404f1167dfad879c1c5334bb7b506b5451ba6f229f017093ab86c2662ca6e7be",
        "93feb86aa1573fbe112cfdc1662b96317aca8ec1d7b02ffa237b2244f49af5b9"),
    "BranchLaw.Profiles": (
        "21b109ed5276c259fd78f6327c319c5a906d52aaffd05dc45a3e699f43e876ae",
        "e9cadbe04e2aa42bbcb224667c387f08fb5942c420bb568c92c1584d2827fe13"),
    "BranchLaw.Proportion": (
        "5a11f1fea51f9d8bfec9df0d4dc4298eb289ff64c1447e046e65837a9731e4ce",
        "4e7b4073d8d211f91b7b2a46e6fbfa37a3f47178792939df68c48e449938e33a"),
    "BranchLaw.Cylinders": (
        "5c7f918a34fcdf23d01ad190369ee80c031a469d3efd9c83977ac7aa6e0ac1e7",
        "55be55a0e55202561238719b999e9be5347bb51aa515c107ea1dcfdb3f588fca"),
    "BranchLaw.Lengths": (
        "6244199d022d6604212eb51861d477993a0930f01859372b468c2278f75ae340",
        "1d55d66403abaafd07ce3758f93cc924d2df9f465bb981fae10cac3eb54467b6"),
    "BranchLaw.Line": (
        "00264cac39f2bf36663aeb547b09f472d7a140f60497d66db52a2ac258c6ef7d",
        "374bc03668e80baff632de405059169b868a11eb2f17fd775160116046a38f61"),
    "BranchLaw.Application": (
        "226ca9b1cb8b17363a4e5165f0ea8fb5c92051f547cf968baea3858771b61ff9",
        "cafd20bf07ff4af7f409768c59ad0c60bd567fbf45125f41a5d0145d4ef1060e"),
    "Interaction.Mixed": (
        "f92c87ac5c92926001139ca2a576c3a96d55ba8e50fdcaba8ed343a7032a8628",
        "671b836b0f312a015e59249202d94a01fe8bb1791412bd45591f818d467cf427"),
    "Interaction.Change": (
        "e946bf9a54cd4a944bfc43029c09196f4bfca663bba2643aedab0e6ff2d0d717",
        "f3c09d276f8cefe733a2d3376a03c6c3c5037c66156553f74904665884859ddd"),
    "Interaction.Loss": (
        "e6cbffdf6975a4677d6b1c5544ed82baeda7ba1882510204f34f3b241aeaeab7",
        "1740b5187c706daa6f4f039c1552b6a65c12ebf271a45b1ab21fb0b0175a0b89"),
    "Interaction.Transfer": (
        "3eb37f2c09ba5639ffebf8f51170b098e0df685cf812cb1572f24985100f81db",
        "4ec9e49fb65ca5afb0c7d03edbf1ccd1ec1d1b70352d53875288c952e97ceaf4"),
    "Interaction.Branches": (
        "8199916859da018ebafdc924b986cde12f6807c4a016388072ef6220d50d22a7",
        "3a06ea56009e0a56c0a29d938c13104644d042a5a7a1366db0a8811be905b962"),
    "Interaction.Average": (
        "c23e9e6e487337a2e623ebade7063f8902c9d79998834dc57975e8df6781a2e5",
        "c991624471a37b829ba249f459f0610d7542dae9a26d274b41e36c53bffc44c0"),
    "Interaction.Rates": (
        "03700b24dfc3a999ef19dad2e8da120fc90a3433b5a8c9cc9167018ce6af39a8",
        "ea1ba43db365f8303dfd14825144f496c2ff5c14ee225868fa33df73024fe38d"),
    "Interaction.Correction": (
        "b1ed7a079a7ac72864401e98459bbbc20b4b84b012931a57096d7c4671036d34",
        "d70527b484f07a2c5d92e3477debcbca596b27fb4c5d813aedd81bdc8449ede0"),
    "Interaction.Bounds": (
        "58e9ba0fda09dba6b2523de66228db08ef0f20a474ba2c750e97b0f668626f95",
        "0be8a2ee4b16a18e0a7599696a53dfaa9d3de0d6a5b5b8ee0d0832dcf32d8b64"),
    "Interaction.Tail": (
        "ec6efb910b5d754e3759203f073a9bffef030f95a078fde9b5b35f7dad37d7b5",
        "0d9bad7841b98fe03226a0e183a4f1076c75aa15607a755efc7380e41150edd2"),
    "Interaction.Modulation": (
        "1b665df3e46f775d0fd41c42312aab232d69d0e0998dd827cb786ca1890d01ed",
        "59117178624e8d210aedb037d15657322df2451791d1245f0966fbaae47a2b18"),
    "Interaction.Moments": (
        "2443561039703ef33eb3171e21dc430fda368b620883988f3fc42bc65c2cbdbe",
        "a0fca89c650975834962e12016cef912c0318b732a0e88b6a011f7e1f0f4fbb9"),
    "Interaction.Maximal": (
        "08fed5747c1b00845251df2ba093eb74c65e5465c7705597ad72b9d8c54bf0a5",
        "18ca2ade1b8d96331b3731843264849210b233dc064ec93be9bc1f7628656d22"),
    "Interaction.Continuity": (
        "49fbcf81c0b106affb066ef0e97db6a5595bbab73278b0a3b886ddf2cc274590",
        "7a9ed79e7debafda89725f59cd30112120206ca4058ec747a7c347e946bdffd6"),
    "Interaction.Application": (
        "994c45bdda1acf14305094f958d4c5e5d3bceab2ab061f42d6f2c03428220df0",
        "8bf64bb42a1ac0715d199b83e979f1d88ed25850411f81d046f8f87e95054301"),
}


def digest(data):
    return sha256(data).hexdigest()


def git(repo, *args):
    return sp.check_output(["git", "-C", repo, *args])


def packages(repo):
    toolchain = git(repo, "show", PIN + ":lean-toolchain").decode().strip()
    assert toolchain == "leanprover/lean4:v4.29.0"
    lock = json.loads(git(repo, "show", PIN + ":lake-manifest.json"))
    assert len(lock["packages"]) == 9
    deps = []
    for pkg in lock["packages"]:
        folder = repo / ".lake/packages" / pkg["name"]
        assert git(folder, "rev-parse", "HEAD").decode().strip() == pkg["rev"], folder
        assert not git(folder, "status", "--porcelain", "--untracked-files=no"), folder
        obj = folder / ".lake/build/lib/lean"
        if obj.is_dir():
            deps.append(obj.resolve(strict=True))
        print("DEPENDENCY", pkg["name"], pkg["rev"], obj.is_dir())
    return deps


def local_sources():
    return {".".join(f.relative_to(HERE).with_suffix("").parts): f.read_bytes()
            for f in HERE.rglob("*.lean")}


def imports(data):
    return re.findall(r"^import ([\w.]+)", data.decode(), re.M)


def relative(mod, ext):
    return Path(mod.replace(".", "/") + ext)


def inputs(data):
    modules = [n for n in imports(data["Routes"]) if not n.startswith("Lean.")]
    assert len(modules) == len(set(modules)) == 143
    assert {n for n in modules if not n.startswith("LatticeRead.")} == set(BASE)
    assert set(data) == set(modules) | {"Routes"}
    for name, (expected, _) in BASE.items():
        assert digest(data[name]) == expected, name
    source = {}
    for mod in [*modules, "Routes"]:
        src = data[mod]
        for dep in imports(src):
            assert dep.startswith(("Mathlib.", "Lean.")) or dep in source, (mod, dep)
        plain = re.sub(r'"[^"]*"|--[^\n]*|/-.*?-/', '', src.decode(), flags=re.S)
        assert not re.search(r"\b(?:axiom|unsafe|admit|sorry|native_decide)\b", plain), mod
        print("SOURCE", mod, digest(src))
        source[mod] = src
    return modules, source


def build(root, deps, modules, source, reuse):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *deps]))
    env["LEAN_NUM_THREADS"] = "2"
    env["TMPDIR"] = str(root)
    bindir = Path(sp.check_output(["lean", "--print-prefix"], cwd=root, env=env,
                                   text=True).strip()) / "bin"
    lean = bindir / "lean"
    version = sp.check_output([lean, "--version"], cwd=root, env=env, text=True).strip()
    assert "version 4.29.0," in version
    print(version, flush=True)

    def run(*args):
        sp.run(args, cwd=root, env=env, check=True)

    for mod, src in source.items():
        f = root / relative(mod, ".lean")
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(src)
        assert all(not (dep / relative(mod, ".olean")).exists() for dep in deps), mod
    flags = ["-j2", "-t0", "-DwarningAsError=true"]
    objects = {}
    earlier = set()
    for name in modules:
        out = relative(name, ".olean")
        if reuse and name in BASE:
            hits = [p / out for p in reuse if (p / out).is_file()]
            assert hits, name
            data = hits[0].read_bytes()
            assert digest(data) == BASE[name][1], name
            assert all(p.read_bytes() == data for p in hits[1:])
            (root / out).write_bytes(data)
            earlier.add(name)
            print("REUSE", name)
        else:
            run(lean, *flags, "-o", out, relative(name, ".lean"))
        objects[name] = digest((root / out).read_bytes())
        if name in earlier:
            assert BASE[name] == (digest(source[name]), objects[name]), name
        print("PAIR", name, digest(source[name]), objects[name], flush=True)
    run(lean, *flags, "Routes.lean")
    pending = [m for m in modules if m not in earlier]
    print("REPLAY", len(pending), flush=True)
    run(bindir / "leanchecker", "-v", *pending)
    for mod in modules:
        assert objects[mod] == digest((root / relative(mod, ".olean")).read_bytes())
    for mod, src in source.items():
        assert src == (root / relative(mod, ".lean")).read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Python assertions are required")
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    repo = Path(sys.argv[1]).resolve(strict=True)
    deps = packages(repo)
    data = local_sources()
    modules, source = inputs(data)
    reuse = [Path(p).resolve(strict=True) for p in sys.argv[2:]]
    with TemporaryDirectory(prefix="strictphase-products-") as tmp:
        build(Path(tmp), deps, modules, source, reuse)
    assert data == local_sources()
    print("PASS isolated build, source and object checks, declarations and kernel replay")


if __name__ == "__main__":
    main()
